module

public import PercolationLooptrees.Proofs.Shared.HullShape
public import PercolationLooptrees.Proofs.Shared.HullPartition
public import PercolationLooptrees.Proofs.Shared.Realization
public import PercolationLooptrees.Proofs.DartMapIsRealizationIsIsomorphic

/-!
# Reconstruction from rooted hulls and a finite interface

The hull rotation sends the hull root to the first hull dart reached from the
original root corner. Walking along each side of the word identifies the
remaining boundary darts by the hull face permutation. The two sides use
opposite directions along the interface.

The darts of each hull and the two orientations of the interface give
coordinates for the original darts. Interface triangles determine all rotation
arrows incident to interface darts. Every other arrow stays in a hull and
agrees with that hull's first-return rotation.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PercolationLooptrees.Proofs.HullDetermine

open InterfaceCount
open HullShape (cycle_vertex_black cycle_vertex_white)
open SubmapPlanar (firstReturn_eq_iterate)

variable {D E : Type} {X : DartMap D Colour} {Y : DartMap E Colour}

/-- Walking in the direction of vertex rotation on one side of the interface. At a letter
of that side, the walk passes along the boundary edge before continuing. -/
private structure Boundary (X : DartMap D Colour) (c : Colour) (t : D) (P : ℕ → Prop) where
  a : ℕ → D
  b : ℕ → D
  start : a 0 = t
  outside : ∀ k, a k ∉ X.hullDarts c t
  inside : ∀ k, P k → b k ∈ X.hullDarts c t
  skip : ∀ k, ¬ P k → X.vertex (a k) = a (k + 1)
  enter : ∀ k, P k → X.vertex (a k) = b k
  leave : ∀ k, P k → X.vertex (X.edge (b k)) = a (k + 1)

private theorem Boundary.walk {c t P} (B : Boundary X c t P) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i + n → ¬ P j) :
    X.vertex^[n] (B.a i) = B.a (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj hj' => h j hj (by omega))]
    exact B.skip _ (h _ (by omega) (by omega))

private theorem Boundary.hit {c t P} (B : Boundary X c t P) {i k : ℕ}
    (hik : i ≤ k) (hk : P k) (h : ∀ j, i ≤ j → j < k → ¬ P j) :
    X.vertex^[k - i + 1] (B.a i) = B.b k := by
  rw [Function.iterate_succ_apply', B.walk i (k - i) (fun j hj hj' => h j hj (by omega)),
    Nat.add_sub_of_le hik]
  exact B.enter k hk

/-- The first hull dart reached from the anchor is the successor of the hull root
in the restricted rotation. -/
private theorem root_return {c : Colour} {t : D} (hX : X.IsWellFormed) (ht : t ∈ X.darts)
    {n : ℕ} (hn : 0 < n) (hh : X.vertex^[n] t ∈ X.hullDarts c t)
    (hmiss : ∀ i < n, X.vertex^[i] t ∉ X.hullDarts c t) :
    ∃ r, X.hullRoot c t = some r ∧ r ∈ X.hullDarts c t ∧
      firstReturn X.vertex (X.hullDarts c t) r = X.vertex^[n] t := by
  let N := Function.minimalPeriod X.vertex t
  have hN : 0 < N := by
    obtain ⟨p, hp, hpt⟩ := hX.vertex_periodic t ht
    exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨p, hp, hpt⟩
  have hnN : n < N := by
    by_contra! h
    apply hmiss (n % N) (lt_of_lt_of_le (Nat.mod_lt _ hN) h)
    rwa [Function.iterate_mod_minimalPeriod_eq]
  cases hr : X.hullRoot c t with
  | none => exact (HullShape.hullRoot_none hr n (by omega) hh).elim
  | some r =>
    obtain ⟨j, hj, hjr, hrS, hlast⟩ := HullShape.hullRoot_some hr
    change j ≤ N - 1 at hj
    change ∀ i, j < i → i ≤ N - 1 → _ at hlast
    have hper (s : ℕ) : X.vertex^[s + N] t = X.vertex^[s] t := by
      rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
    refine ⟨r, rfl, hrS, ?_⟩
    rw [← hjr]
    have hsum : (N - j + n) + j = n + N := by omega
    have hh' : X.vertex^[N - j + n] (X.vertex^[j] t) = X.vertex^[n] t := by
      rw [← Function.iterate_add_apply, hsum, hper]
    rw [firstReturn_eq_iterate (by omega) (hh' ▸ hh) ?_, hh']
    intro i hi hin
    rw [← Function.iterate_add_apply]
    by_cases h : i + j < N
    · exact hlast _ (by omega) (by omega)
    · have he : i + j = (i + j - N) + N := by omega
      rw [he, hper]
      exact hmiss _ (by omega)

private theorem Boundary.anchor {c t P} (B : Boundary X c t P)
    (hX : X.IsWellFormed) (ht : t ∈ X.darts) {k : ℕ} (hk : P k)
    (h : ∀ j < k, ¬ P j) :
    ∃ r, X.hullRoot c t = some r ∧ r ∈ X.hullDarts c t ∧
      firstReturn X.vertex (X.hullDarts c t) r = B.b k := by
  have he : X.vertex^[k + 1] t = B.b k := by
    simpa only [B.start, Nat.sub_zero] using B.hit (Nat.zero_le k) hk (fun j _ hj => h j hj)
  have hm (j : ℕ) (hj : j < k + 1) : X.vertex^[j] t ∉ X.hullDarts c t := by
    have hj' : X.vertex^[j] t = B.a j := by
      simpa only [B.start, Nat.zero_add] using B.walk 0 j (fun q _ hq => h q (by omega))
    rw [hj']
    exact B.outside _
  obtain ⟨r, hr, hrS, hret⟩ := root_return hX ht (Nat.succ_pos k) (he ▸ B.inside k hk) hm
  exact ⟨r, hr, hrS, hret.trans he⟩

private theorem Boundary.step {c t P} (B : Boundary X c t P) {j k : ℕ}
    (hjk : j < k) (hj : P j) (hk : P k) (h : ∀ i, j < i → i < k → ¬ P i) :
    (X.hullColouredAt c t).face (B.b j) = B.b k := by
  have he : X.vertex^[k - (j + 1) + 1 + 1] (X.edge (B.b j)) = B.b k := by
    rw [Function.iterate_succ_apply, B.leave j hj]
    exact B.hit (by omega) hk (fun i hi hi' => h i (by omega) hi')
  change firstReturn X.vertex (X.hullDarts c t) (X.edge (B.b j)) = B.b k
  rw [firstReturn_eq_iterate (by omega) (he ▸ B.inside k hk) ?_, he]
  intro i hi hik
  obtain ⟨u, rfl⟩ : ∃ u, i = u + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply, B.leave j hj,
    B.walk (j + 1) u (fun q hq hq' => h q (by omega) (by omega))]
  exact B.outside _

private theorem Boundary.align {c : Colour} {t : D} {s : E} {P : ℕ → Prop}
    (A : Boundary X c t P) (B : Boundary Y c s P)
    (hX : X.IsWellFormed) (hY : Y.IsWellFormed) (ht : t ∈ X.darts) (hs : s ∈ Y.darts)
    {f : D → E}
    (hr : (X.hullRoot c t).map f = Y.hullRoot c s)
    (hf : ∀ d ∈ X.hullDarts c t, f (X.edge d) = Y.edge (f d) ∧
      f (firstReturn X.vertex (X.hullDarts c t) d) =
        firstReturn Y.vertex (Y.hullDarts c s) (f d)) :
    ∀ k, P k → f (A.b k) = B.b k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hprev : ∃ j < k, P j
    · obtain ⟨j₀, hj₀, hP₀⟩ := hprev
      let j := Nat.findGreatest P (k - 1)
      have hjk : j < k := lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)
      have hj : P j := Nat.findGreatest_spec (by omega : j₀ ≤ k - 1) hP₀
      have hgap (i : ℕ) (hi : j < i) (hik : i < k) : ¬ P i :=
        Nat.findGreatest_is_greatest hi (by omega)
      rw [← A.step hjk hj hk hgap, ← B.step hjk hj hk hgap]
      change f (firstReturn X.vertex (X.hullDarts c t) (X.edge (A.b j))) =
        firstReturn Y.vertex (Y.hullDarts c s) (Y.edge (B.b j))
      have hmem := A.inside j hj
      rw [(hf _ (HullShape.hullDarts_edge hX hmem)).2, (hf _ hmem).1, ih j hjk hj]
    · have hfirst (j : ℕ) (hj : j < k) : ¬ P j := fun h => hprev ⟨j, hj, h⟩
      obtain ⟨r, har, hrS, ha⟩ := A.anchor hX ht hk hfirst
      obtain ⟨u, hbr, _, hb⟩ := B.anchor hY hs hk hfirst
      rw [har, hbr] at hr
      have hru : f r = u := Option.some.inj hr
      rw [← ha, (hf r hrS).2, hru, hb]

private theorem mixed_outside {d : ℕ → D} {p : ℕ} (hX : X.IsColTri)
    (hc : IsCycle X d p) (k : ℕ) :
    (d k ∉ X.hullDarts .white (d 0) ∧ X.edge (d k) ∉ X.hullDarts .white (d 0)) ∧
    (d k ∉ X.hullDarts .black (X.edge (d 0)) ∧
      X.edge (d k) ∉ X.hullDarts .black (X.edge (d 0))) := by
  have hw := HullShape.cycle_not_mem hX hc k
  have hb : X.edge (d k) ∉ X.hullDarts .black (X.edge (d 0)) := by
    rintro ⟨-, h | h⟩
    · have hcol := deco_of_inCluster hX (hc.black 0) h.2
      rw [hX.1.edge_edge _ (hc.mem k), hc.white k] at hcol
      cases hcol
    · exact h (blackExterior_cycle hX hc k)
  refine ⟨⟨hw, ?_⟩, ⟨fun h => hb (HullShape.hullDarts_edge hX.1 h), hb⟩⟩
  intro h
  apply hw
  simpa only [hX.1.edge_edge _ (hc.mem k)] using HullShape.hullDarts_edge hX.1 h

private theorem edge_next_white {d : ℕ → D} {p : ℕ} (hX : X.IsColTri)
    (hc : IsCycle X d p) {k : ℕ} (hk : X.interfaceLetter (d k) = .white) :
    X.edge (d (k + 1)) = X.face (d k) := by
  rcases cycle_edge_next hX hc k with h | h
  · exact h.2
  · rw [hk] at h
    cases h.1

private theorem edge_next_black {d : ℕ → D} {p : ℕ} (hX : X.IsColTri)
    (hc : IsCycle X d p) {k : ℕ} (hk : X.interfaceLetter (d k) = .black) :
    X.edge (d (k + 1)) = X.face (X.face (d k)) := by
  rcases cycle_edge_next hX hc k with h | h
  · rw [hk] at h
    cases h.1
  · exact h.2

private def reverseIndex (p k : ℕ) : ℕ := p - k % p

private theorem reverse_step {d : ℕ → D} {p : ℕ} (hc : IsCycle X d p) (k : ℕ) :
    d (reverseIndex p (k + 1) + 1) = d (reverseIndex p k) := by
  unfold reverseIndex
  have hlt := Nat.mod_lt k hc.pos
  have hn : (k + 1) % p = (k % p + 1) % p := by
    rw [Nat.add_mod k 1 p, Nat.add_mod (k % p) 1 p, Nat.mod_mod]
  rw [hn]
  by_cases h : k % p + 1 < p
  · rw [Nat.mod_eq_of_lt h]
    congr 1
    omega
  · have he : k % p + 1 = p := by omega
    rw [he, Nat.mod_self, Nat.sub_zero]
    have h' : p - k % p = 1 := by omega
    rw [h', Nat.add_comm, hc.per]

private def whiteBoundary {d : ℕ → D} {p : ℕ} (hX : X.IsColTri) (hc : IsCycle X d p)
    {P : ℕ → Prop} (hP : ∀ k, P k ↔ X.interfaceLetter (d (reverseIndex p (k + 1))) = .white) :
    Boundary X .white (d 0) P where
  a k := d (reverseIndex p k)
  b k := X.face (X.face (d (reverseIndex p (k + 1))))
  start := by simpa [reverseIndex] using hc.per 0
  outside k := (mixed_outside hX hc _).1.1
  inside k hk := HullShape.cycle_e_mem hX hc ((hP k).mp hk)
  skip k hk := by
    rw [← reverse_step hc k]
    apply cycle_vertex_black hX hc
    cases h : X.interfaceLetter (d (reverseIndex p (k + 1))) with
    | white => exact (hk ((hP k).mpr h)).elim
    | black => rfl
  enter k hk := by rw [← reverse_step hc k, cycle_vertex_white hX hc ((hP k).mp hk)]
  leave k _ := vertex_edge_ff hX (hc.mem _)

private def blackBoundary {d : ℕ → D} {p : ℕ} (hX : X.IsColTri) (hc : IsCycle X d p)
    {P : ℕ → Prop} (hP : ∀ k, P k ↔ X.interfaceLetter (d k) = .black) :
    Boundary X .black (X.edge (d 0)) P where
  a k := X.edge (d k)
  b k := X.face (d k)
  start := rfl
  outside k := (mixed_outside hX hc k).2.2
  inside k hk := ⟨face_mem hX.1 (hc.mem k), Or.inl
    (black_boundary_cluster hX (hc.mem k) (hc.black k) ((hP k).mp hk) (blackCluster_cycle hX hc k))⟩
  skip k hk := by
    change X.face (d k) = X.edge (d (k + 1))
    symm
    apply edge_next_white hX hc
    cases h : X.interfaceLetter (d k) with
    | white => rfl
    | black => exact (hk ((hP k).mpr h)).elim
  enter _ _ := rfl
  leave k hk := (edge_next_black hX hc ((hP k).mp hk)).symm

private theorem reverse_index_covers {d : ℕ → D} {p : ℕ} (hc : IsCycle X d p) (i : ℕ) :
    d (reverseIndex p (p - i % p - 1 + 1)) = d i := by
  unfold reverseIndex
  have hi := Nat.mod_lt i hc.pos
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p - i % p)]
  by_cases hz : i % p = 0
  · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, cycle_mod hc i, hz]
    simpa using hc.per 0
  · rw [Nat.mod_eq_of_lt (by omega : p - i % p < p), Nat.sub_sub_self (by omega), ← cycle_mod hc]

/-- The two interface orientations and the two hulls give coordinates for all darts. -/
private def decode {W B : Type} {p : ℕ} (X : DartMap D Colour) (d : ℕ → D)
    (w : W → D) (b : B → D) : W ⊕ B ⊕ Fin p ⊕ Fin p → D
  | .inl x => w x
  | .inr (.inl x) => b x
  | .inr (.inr (.inl i)) => d i
  | .inr (.inr (.inr i)) => X.edge (d i)

private theorem decode_injective {W B : Type} {d : ℕ → D} {p : ℕ} (hX : X.IsColTri)
    (hc : IsCycle X d p) {w : W → D} {b : B → D}
    (hw : Function.Injective w) (hb : Function.Injective b)
    (hwS : ∀ x, w x ∈ X.hullDarts .white (d 0))
    (hbS : ∀ x, b x ∈ X.hullDarts .black (X.edge (d 0)))
    (hdis : Disjoint (X.hullDarts .white (d 0)) (X.hullDarts .black (X.edge (d 0)))) :
    Function.Injective (decode (p := p) X d w b) := by
  have hd := Set.disjoint_left.mp hdis
  have hwb (i j : ℕ) : d i ≠ X.edge (d j) := by
    intro he
    have hcol := congrArg X.deco he
    rw [hc.white i, hc.black j] at hcol
    cases hcol
  rintro (a | b₁ | i | i) (a' | b₂ | j | j) h <;> simp only [decode] at h
  · exact congrArg Sum.inl (hw h)
  · exact (hd (h ▸ hwS a) (hbS b₂)).elim
  · exact ((mixed_outside hX hc _).1.1 (h ▸ hwS a)).elim
  · exact ((mixed_outside hX hc _).1.2 (h ▸ hwS a)).elim
  · exact (hd (hwS a') (h ▸ hbS b₁)).elim
  · rw [hb h]
  · exact ((mixed_outside hX hc _).2.1 (h ▸ hbS b₁)).elim
  · exact ((mixed_outside hX hc _).2.2 (h ▸ hbS b₁)).elim
  · exact ((mixed_outside hX hc _).1.1 (h.symm ▸ hwS a')).elim
  · exact ((mixed_outside hX hc _).2.1 (h.symm ▸ hbS b₂)).elim
  · rw [Fin.ext (hc.inj i j i.isLt j.isLt h)]
  · exact (hwb _ _ h).elim
  · exact ((mixed_outside hX hc _).1.2 (h.symm ▸ hwS a')).elim
  · exact ((mixed_outside hX hc _).2.2 (h.symm ▸ hbS b₂)).elim
  · exact (hwb _ _ h.symm).elim
  · rw [Fin.ext (hc.inj i j i.isLt j.isLt (edge_injOn hX.1 (hc.mem i) (hc.mem j) h))]

private theorem decode_range {W B : Type} {ρ : D} {p : ℕ} {d : ℕ → D}
    (hX : X.IsColTri) (hn : X.IsNice) (hρ : X.root = some ρ)
    (hp : 0 < Function.minimalPeriod X.interfaceNext ρ)
    (hd : ∀ k, d k = X.interfaceNext^[k] ρ) (hc : IsCycle X d p)
    {w : W → D} {b : B → D} (hw : Set.range w = X.hullDarts .white ρ)
    (hb : Set.range b = X.hullDarts .black (X.edge ρ)) :
    Set.range (decode (p := p) X d w b) = X.darts := by
  ext x
  constructor
  · rintro ⟨a | b₁ | i | i, rfl⟩
    · exact (hw ▸ Set.mem_range_self a : w a ∈ X.hullDarts .white ρ).1
    · exact (hb ▸ Set.mem_range_self b₁ : b b₁ ∈ X.hullDarts .black (X.edge ρ)).1
    · exact hc.mem i
    · exact hX.1.edge_mem _ (hc.mem i)
  · intro hx
    rcases DartMap.darts_subset_hullDarts_union hX hn hρ hp hx with (h | h) | ⟨k, h | h⟩
    · obtain ⟨a, rfl⟩ := hw.symm ▸ h
      exact ⟨.inl a, rfl⟩
    · obtain ⟨a, rfl⟩ := hb.symm ▸ h
      exact ⟨.inr (.inl a), rfl⟩
    · exact ⟨.inr (.inr (.inl ⟨k % p, Nat.mod_lt _ hc.pos⟩)),
        (cycle_mod hc k).symm.trans ((hd k).trans h.symm)⟩
    · exact ⟨.inr (.inr (.inr ⟨k % p, Nat.mod_lt _ hc.pos⟩)),
        (congrArg X.edge ((cycle_mod hc k).symm.trans (hd k))).trans h.symm⟩

private theorem matching_arrows {d : ℕ → D} {e : ℕ → E} {p : ℕ}
    (hX : X.IsColTri) (hY : Y.IsColTri) (hc : IsCycle X d p) (hd : IsCycle Y e p)
    {f : D → E} (hD : ∀ k, f (d k) = e k) (hE : ∀ k, f (X.edge (d k)) = Y.edge (e k))
    (hW : ∀ k, X.interfaceLetter (d k) = .white →
      f (X.face (X.face (d k))) = Y.face (Y.face (e k)))
    (hB : ∀ k, X.interfaceLetter (d k) = .black → f (X.face (d k)) = Y.face (e k))
    (hL : ∀ k, X.interfaceLetter (d k) = Y.interfaceLetter (e k))
    (hWE : ∀ k, X.interfaceLetter (d k) = .white →
      f (X.edge (X.face (X.face (d k)))) = Y.edge (Y.face (Y.face (e k))))
    (hBE : ∀ k, X.interfaceLetter (d k) = .black →
      f (X.edge (X.face (d k))) = Y.edge (Y.face (e k))) :
    (∀ z ∈ gam X.edge d, f (X.vertex z) = Y.vertex (f z)) ∧
    (∀ z ∈ gam X.edge d, ∃ a ∈ X.darts, X.vertex a = z ∧ f (X.vertex a) = Y.vertex (f a)) := by
  have whiteOut (k : ℕ) : f (X.vertex (d (k + 1))) = Y.vertex (f (d (k + 1))) := by
    rw [hD]
    cases h : X.interfaceLetter (d k) with
    | white =>
      rw [cycle_vertex_white hX hc h, cycle_vertex_white hY hd ((hL k).symm.trans h), hW k h]
    | black =>
      rw [cycle_vertex_black hX hc h, cycle_vertex_black hY hd ((hL k).symm.trans h), hD]
  have blackOut (k : ℕ) : f (X.vertex (X.edge (d k))) = Y.vertex (f (X.edge (d k))) := by
    rw [hE]
    change f (X.face (d k)) = Y.face (e k)
    cases h : X.interfaceLetter (d k) with
    | white => rw [← edge_next_white hX hc h, ← edge_next_white hY hd ((hL k).symm.trans h), hE]
    | black => exact hB k h
  have hp := hc.pos
  have prev (k : ℕ) : ∃ j, d (j + 1) = d k := by
    refine ⟨k + p - 1, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k + p), hc.per]
  refine ⟨?_, ?_⟩
  · rintro z ⟨k, rfl | rfl⟩
    · obtain ⟨j, hj⟩ := prev k
      simpa only [hj] using whiteOut j
    · exact blackOut k
  · rintro z ⟨k, rfl | rfl⟩
    · cases h : X.interfaceLetter (d k) with
      | white =>
        refine ⟨_, hX.1.edge_mem _ (face_mem hX.1 (face_mem hX.1 (hc.mem k))),
          vertex_edge_ff hX (hc.mem k), ?_⟩
        rw [vertex_edge_ff hX (hc.mem k), hD, hWE k h, vertex_edge_ff hY (hd.mem k)]
      | black => exact ⟨_, hc.mem (k + 1), cycle_vertex_black hX hc h, whiteOut k⟩
    · obtain ⟨j, hj⟩ := prev k
      rw [← hj]
      cases h : X.interfaceLetter (d j) with
      | white => exact ⟨_, hX.1.edge_mem _ (hc.mem j), (edge_next_white hX hc h).symm, blackOut j⟩
      | black =>
        refine ⟨_, hX.1.edge_mem _ (face_mem hX.1 (hc.mem j)), (edge_next_black hX hc h).symm, ?_⟩
        change f (X.face (X.face (d j))) = Y.vertex (f (X.edge (X.face (d j))))
        rw [← edge_next_black hX hc h, hE, hBE j h]
        exact edge_next_black hY hd ((hL j).symm.trans h)

private theorem side_excludes_step {ρ : D} (hX : X.IsColTri) (hn : X.IsNice)
    (hr : X.root = some ρ) (hp : 0 < Function.minimalPeriod X.interfaceNext ρ) {x : D} :
    (x ∈ X.hullDarts .white ρ → X.vertex x ∉ X.hullDarts .black (X.edge ρ)) ∧
    (x ∈ X.hullDarts .black (X.edge ρ) → X.vertex x ∉ X.hullDarts .white ρ) := by
  constructor
  · intro hx hy
    have hw : X.AtHullVertex .white ρ (X.vertex x) := ⟨x, Or.inr hx, 1, rfl⟩
    have hb : X.AtHullVertex .black (X.edge ρ) (X.vertex x) := ⟨_, Or.inr hy, 0, rfl⟩
    rcases DartMap.atHullVertex_xor hX hn hr hp hy.1 with h | h
    · exact h.2 hb
    · exact h.2 hw
  · intro hx hy
    have hb : X.AtHullVertex .black (X.edge ρ) (X.vertex x) := ⟨x, Or.inr hx, 1, rfl⟩
    have hw : X.AtHullVertex .white ρ (X.vertex x) := ⟨_, Or.inr hy, 0, rfl⟩
    rcases DartMap.atHullVertex_xor hX hn hr hp hy.1 with h | h
    · exact h.2 hb
    · exact h.2 hw

/-- At a hull dart, a rotation arrow entering the interface is determined by the
interface predecessor. When neither image enters the interface, each rotation
agrees with its first return to the corresponding hull. -/
private theorem recover_rotation {f : D → E} (hX : X.IsWellFormed) (hY : Y.IsWellFormed)
    (hf : Set.BijOn f X.darts Y.darts) {G : Set D} {G' : Set E}
    (hG : Set.SurjOn f G G')
    (hpred : ∀ z ∈ G, ∃ a ∈ X.darts, X.vertex a = z ∧ f (X.vertex a) = Y.vertex (f a))
    {S : Set D} {S' : Set E} {x : D} (hx : x ∈ X.darts)
    (hside : X.vertex x ∈ S ∪ G) (hside' : Y.vertex (f x) ∈ S' ∪ G')
    (hret : f (firstReturn X.vertex S x) = firstReturn Y.vertex S' (f x)) :
    f (X.vertex x) = Y.vertex (f x) := by
  by_cases hv : X.vertex x ∈ G
  · obtain ⟨a, ha, he, hc⟩ := hpred _ hv
    rwa [vertex_injOn hX ha hx he] at hc
  have hv' : Y.vertex (f x) ∉ G' := by
    intro hy
    obtain ⟨z, hz, hfz⟩ := hG hy
    obtain ⟨a, ha, he, hc⟩ := hpred z hz
    have hfa : Y.vertex (f a) = Y.vertex (f x) := hc.symm.trans ((congrArg f he).trans hfz)
    have hax := hf.injOn ha hx (vertex_injOn hY (hf.mapsTo ha) (hf.mapsTo hx) hfa)
    exact hv (hax ▸ he.symm ▸ hz)
  have he {A : Type} {g : A → A} {T : Set A} {a : A} (ha : g a ∈ T) :
      firstReturn g T a = g a :=
    firstReturn_eq_iterate (k := 1) Nat.zero_lt_one ha (fun _ _ _ => by omega)
  rwa [he (hside.resolve_right hv), he (hside'.resolve_right hv')] at hret

private theorem return_mem (hX : X.IsWellFormed) {c : Colour} {t x : D}
    (hx : x ∈ X.hullDarts c t) : firstReturn X.vertex (X.hullDarts c t) x ∈ X.hullDarts c t := by
  obtain ⟨n, hn, he⟩ := hX.vertex_periodic x hx.1
  obtain ⟨_, _, hk, _, hret⟩ := HullTransport.DartMap.firstReturn_spec
    (g := X.vertex) (S := X.hullDarts c t) (x := x)
    ⟨n - 1, by rwa [Nat.sub_add_cancel hn, he]⟩
  exact hret.symm ▸ hk

end PercolationLooptrees.Proofs.HullDetermine

namespace PercolationLooptrees

open Proofs.HullDetermine Proofs.InterfaceCount

/-- A finite interface and the two rooted coloured hulls determine the triangulation. -/
theorem DartMap.isIsomorphic_of_hulls {D D' : Type} {X : DartMap D Colour} {Y : DartMap D' Colour}
    (hX : X.IsColTri) (hY : Y.IsColTri) (hnX : X.IsNice) (hnY : Y.IsNice)
    (hfin : X.whitePerimeter ≠ ⊤ ∧ X.blackPerimeter ≠ ⊤)
    (hW : X.whiteHullColoured.IsIsomorphic Y.whiteHullColoured)
    (hB : X.blackHullColoured.IsIsomorphic Y.blackHullColoured)
    (hw : X.necklaceWord = Y.necklaceWord) : X.IsIsomorphic Y := by
  classical
  have hnX' := hnX
  have hnY' := hnY
  obtain ⟨ρ, hρ, hρd, -, -⟩ := hnX'
  obtain ⟨τ, hτ, hτd, -, -⟩ := hnY'
  let p := Function.minimalPeriod X.interfaceNext ρ
  let q := Function.minimalPeriod Y.interfaceNext τ
  let d (k : ℕ) := X.interfaceNext^[k] ρ
  let e (k : ℕ) := Y.interfaceNext^[k] τ
  have hp : 0 < p := DartMap.interface_periodic hX hnX hρ (Or.inr (Or.inr (Or.inl hfin.1)))
  simp only [DartMap.necklaceWord, hρ, hτ] at hw
  change (List.range p).map (fun k => X.interfaceLetter (d k)) =
    (List.range q).map (fun k => Y.interfaceLetter (e k)) at hw
  have hpq : p = q := by simpa using congrArg List.length hw
  have hq : 0 < q := hpq ▸ hp
  have hc : IsCycle X d p := isCycle_iterate hX hnX hρ hp
  have hd : IsCycle Y e p := hpq.symm ▸ isCycle_iterate hY hnY hτ hq
  have hL (k : ℕ) : X.interfaceLetter (d k) = Y.interfaceLetter (e k) := by
    rw [cycle_mod hc k, cycle_mod hd k]
    have hi := Nat.mod_lt k hp
    have hj : k % p < q := hpq ▸ hi
    have hh := congrArg (fun l : List Colour => l[k % p]?) hw
    simpa [hi, hj] using hh
  simp only [DartMap.whiteHullColoured, DartMap.blackHullColoured, hρ, hτ] at hW hB
  obtain ⟨w, hwbij, hwr, hwcomm⟩ := hW
  obtain ⟨b, hbbij, hbr, hbcomm⟩ := hB
  let W := ↥(X.hullDarts .white ρ)
  let B := ↥(X.hullDarts .black (X.edge ρ))
  let I := W ⊕ B ⊕ Fin p ⊕ Fin p
  let dx : I → D := decode X d Subtype.val Subtype.val
  let dy : I → D' := decode Y e (fun x : W => w x) (fun x : B => b x)
  have hwY (x : W) : w x ∈ Y.hullDarts .white τ := hwbij.mapsTo x.property
  have hbY (x : B) : b x ∈ Y.hullDarts .black (Y.edge τ) := hbbij.mapsTo x.property
  have hdx : Function.Injective dx := decode_injective hX hc Subtype.val_injective Subtype.val_injective
    Subtype.property Subtype.property (DartMap.hullDarts_disjoint hX hnX hρ hp)
  have hdy : Function.Injective dy := decode_injective hY hd
    (fun {x y : W} h => Subtype.ext (hwbij.injOn x.property y.property h))
    (fun {x y : B} h => Subtype.ext (hbbij.injOn x.property y.property h))
    hwY hbY (DartMap.hullDarts_disjoint hY hnY hτ hq)
  have hxrange : Set.range dx = X.darts := decode_range hX hnX hρ hp (fun _ => rfl) hc
    Subtype.range_coe Subtype.range_coe
  have hyrange : Set.range dy = Y.darts := decode_range hY hnY hτ hq (fun _ => rfl) hd
    (by rw [Set.range_comp', Subtype.range_coe]; exact hwbij.image_eq)
    (by rw [Set.range_comp', Subtype.range_coe]; exact hbbij.image_eq)
  let : Nonempty I := ⟨.inr (.inr (.inl ⟨0, hp⟩))⟩
  let f : D → D' := dy ∘ Function.invFun dx
  have hindex (i : I) : f (dx i) = dy i :=
    congrArg dy (Function.leftInverse_invFun hdx i)
  have hf : Set.BijOn f X.darts Y.darts := by
    rw [← hxrange, ← hyrange]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨i, (hindex i).symm⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      rw [hindex, hindex] at h
      rw [hdy h]
    · rintro _ ⟨i, rfl⟩
      exact ⟨dx i, ⟨i, rfl⟩, hindex i⟩
  have hfw {x : D} (hx : x ∈ X.hullDarts .white ρ) : f x = w x := hindex (.inl ⟨x, hx⟩)
  have hfb {x : D} (hx : x ∈ X.hullDarts .black (X.edge ρ)) : f x = b x :=
    hindex (.inr (.inl ⟨x, hx⟩))
  have hfD (k : ℕ) : f (d k) = e k := by
    rw [cycle_mod hc k, cycle_mod hd k]
    exact hindex (.inr (.inr (.inl ⟨k % p, Nat.mod_lt _ hp⟩)))
  have hfE (k : ℕ) : f (X.edge (d k)) = Y.edge (e k) := by
    rw [cycle_mod hc k, cycle_mod hd k]
    exact hindex (.inr (.inr (.inr ⟨k % p, Nat.mod_lt _ hp⟩)))
  have hedge (x : D) (hx : x ∈ X.darts) : f (X.edge x) = Y.edge (f x) := by
    rcases DartMap.darts_subset_hullDarts_union hX hnX hρ hp hx with (h | h) | ⟨k, h | h⟩
    · rw [hfw h, hfw (Proofs.HullShape.hullDarts_edge hX.1 h)]
      exact (hwcomm x h).1
    · rw [hfb h, hfb (Proofs.HullShape.hullDarts_edge hX.1 h)]
      exact (hbcomm x h).1
    · rw [h]
      exact (hfE k).trans (congrArg Y.edge (hfD k).symm)
    · rw [h, hX.1.edge_edge _ (hc.mem k), hfE, hY.1.edge_edge _ (hd.mem k), hfD]
  have hfW (k : ℕ) (hk : X.interfaceLetter (d k) = .white) :
      f (X.face (X.face (d k))) = Y.face (Y.face (e k)) := by
    let j := p - k % p - 1
    let P (i : ℕ) := X.interfaceLetter (d (reverseIndex p (i + 1))) = .white
    let A := whiteBoundary hX hc (P := P) (fun _ => Iff.rfl)
    let B' := whiteBoundary hY hd (P := P) (fun i => by rw [← hL])
    have ha := A.align B' hX.1 hY.1 hρd hτd hwr
      (fun x hx => ⟨(hwcomm x hx).1, (hwcomm x hx).2.1⟩) j
    have hdx' : d (reverseIndex p (j + 1)) = d k := reverse_index_covers hc k
    have hdy' : e (reverseIndex p (j + 1)) = e k := reverse_index_covers hd k
    have hj : P j := by dsimp only [P]; rwa [hdx']
    specialize ha hj
    change w (X.face (X.face (d (reverseIndex p (j + 1))))) =
      Y.face (Y.face (e (reverseIndex p (j + 1)))) at ha
    rw [hdx', hdy'] at ha
    rw [hfw (Proofs.HullShape.cycle_e_mem hX hc hk)]
    exact ha
  have hfB (k : ℕ) (hk : X.interfaceLetter (d k) = .black) :
      f (X.face (d k)) = Y.face (e k) := by
    let P (i : ℕ) := X.interfaceLetter (d i) = .black
    let A := blackBoundary hX hc (P := P) (fun _ => Iff.rfl)
    let B' := blackBoundary hY hd (P := P) (fun i => by rw [← hL])
    have ha := A.align B' hX.1 hY.1 (hX.1.edge_mem _ hρd) (hY.1.edge_mem _ hτd) hbr
      (fun x hx => ⟨(hbcomm x hx).1, (hbcomm x hx).2.1⟩) k hk
    have hm : X.face (d k) ∈ X.hullDarts .black (X.edge ρ) := A.inside k hk
    rw [hfb hm]
    exact ha
  obtain ⟨hout, hpred⟩ := matching_arrows hX hY hc hd hfD hfE hfW hfB hL
    (fun k hk => (hedge _ (face_mem hX.1 (face_mem hX.1 (hc.mem k)))).trans
      (congrArg Y.edge (hfW k hk)))
    (fun k hk => (hedge _ (face_mem hX.1 (hc.mem k))).trans (congrArg Y.edge (hfB k hk)))
  have hsurj : Set.SurjOn f (gam X.edge d) (gam Y.edge e) := by
    rintro z ⟨k, rfl | rfl⟩
    · exact ⟨d k, ⟨k, Or.inl rfl⟩, hfD k⟩
    · exact ⟨X.edge (d k), ⟨k, Or.inr rfl⟩, hfE k⟩
  have hrot (x : D) (hx : x ∈ X.darts) : f (X.vertex x) = Y.vertex (f x) := by
    have hxv := DartMap.darts_subset_hullDarts_union hX hnX hρ hp (hX.1.vertex_mem x hx)
    have hyv := DartMap.darts_subset_hullDarts_union hY hnY hτ hq (hY.1.vertex_mem (f x) (hf.mapsTo hx))
    rcases DartMap.darts_subset_hullDarts_union hX hnX hρ hp hx with (h | h) | h
    · have hYx : f x ∈ Y.hullDarts .white τ := by rw [hfw h]; exact hwbij.mapsTo h
      have hh := (hwcomm x h).2.1
      change w (firstReturn X.vertex (X.hullDarts .white ρ) x) =
        firstReturn Y.vertex (Y.hullDarts .white τ) (w x) at hh
      have hm := return_mem hX.1 h
      apply recover_rotation hX.1 hY.1 hf hsurj hpred hx
        (S := X.hullDarts .white ρ) (S' := Y.hullDarts .white τ)
      · exact hxv.imp (fun g => g.resolve_right ((side_excludes_step hX hnX hρ hp).1 h)) id
      · exact hyv.imp (fun g => g.resolve_right ((side_excludes_step hY hnY hτ hq).1 hYx)) id
      · rwa [hfw h, hfw hm]
    · have hYx : f x ∈ Y.hullDarts .black (Y.edge τ) := by rw [hfb h]; exact hbbij.mapsTo h
      have hh := (hbcomm x h).2.1
      change b (firstReturn X.vertex (X.hullDarts .black (X.edge ρ)) x) =
        firstReturn Y.vertex (Y.hullDarts .black (Y.edge τ)) (b x) at hh
      have hm := return_mem hX.1 h
      apply recover_rotation hX.1 hY.1 hf hsurj hpred hx
        (S := X.hullDarts .black (X.edge ρ)) (S' := Y.hullDarts .black (Y.edge τ))
      · exact hxv.imp (fun g => g.resolve_left ((side_excludes_step hX hnX hρ hp).2 h)) id
      · exact hyv.imp (fun g => g.resolve_left ((side_excludes_step hY hnY hτ hq).2 hYx)) id
      · rwa [hfb h, hfb hm]
    · exact hout x h
  refine ⟨f, hf, ?_, fun x hx => ⟨hedge x hx, hrot x hx, ?_⟩⟩
  · rw [hρ, hτ]
    exact congrArg some (hfD 0)
  · rcases DartMap.darts_subset_hullDarts_union hX hnX hρ hp hx with (h | h) | ⟨k, h | h⟩
    · rw [hfw h]; exact (hwcomm x h).2.2
    · rw [hfb h]; exact (hbcomm x h).2.2
    · rw [h, hfD, hc.white, hd.white]
    · rw [h, hfE, hc.black, hd.black]

/-- On each pair of finite perimeters, the two local hulls and the word determine the map. -/
theorem Proofs.HullDetermine.injOn_of
    (hH2 : ∀ {D : Type} {X : DartMap D Colour}, X.IsColTri → X.IsNice →
      X.whiteHullColoured.IsRealization X.whiteHullColoured.toLocal ∧
        X.blackHullColoured.IsRealization X.blackHullColoured.toLocal)
    (n m : ℕ) :
    Set.InjOn (fun M : LocalMap Colour => (M.whiteHullColoured, M.blackHullColoured, M.necklaceWord))
      {M | M.IsTriangulationLimit ∧ M.IsNice ∧ M.whitePerimeter = (n : ℕ∞) ∧
        M.blackPerimeter = (m : ℕ∞)} := by
  intro M hM N hN h
  obtain ⟨hMt, hMn, hMw, hMb⟩ := hM
  obtain ⟨hNt, hNn, _, _⟩ := hN
  have hMr := M.realize_isRealization
  have hNr := N.realize_isRealization
  have hX := hMt.isColTri_of_isRealization hMr
  have hY := hNt.isColTri_of_isRealization hNr
  obtain ⟨hXW, hXB⟩ := hH2 hX hMn
  obtain ⟨hYW, hYB⟩ := hH2 hY hNn
  have hw := congrArg Prod.fst h
  have hb := congrArg (fun z => z.2.1) h
  have hl := congrArg (fun z => z.2.2) h
  change M.realize.whiteHullColoured.toLocal = N.realize.whiteHullColoured.toLocal at hw
  change M.realize.blackHullColoured.toLocal = N.realize.blackHullColoured.toLocal at hb
  have hW := hXW.isIsomorphic_of (hw.symm ▸ hYW)
  have hB := hXB.isIsomorphic_of (hb.symm ▸ hYB)
  have hfin : M.realize.whitePerimeter ≠ ⊤ ∧ M.realize.blackPerimeter ≠ ⊤ := by
    change M.whitePerimeter = _ at hMw
    change M.blackPerimeter = _ at hMb
    change M.whitePerimeter ≠ ⊤ ∧ M.blackPerimeter ≠ ⊤
    rw [hMw, hMb]
    exact ⟨ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩
  have hi := DartMap.isIsomorphic_of_hulls hX hY hMn hNn hfin hW hB hl
  exact hMr.toLocal_eq.symm.trans ((hi.toLocal_eq hMr.1.isClosed).trans hNr.toLocal_eq)

end PercolationLooptrees
