/-
  Tao102dTier1.DodecahedronAlpha
  Pure-Init Lean 4.34.1 formalization (ZERO Mathlib, ZERO sorry, ZERO native_decide)
  of the 1-line double-counting proof that the 20-vertex dodecahedral graph G
  (the face-adjacency graph of the regular icosahedron) has independence number
  alpha(G) <= 8 < 12, and in fact alpha(G) = 8.

  Consequence for Lemma B (N = 12): any 12 vertices of G (or any assignment of
  12 unit vectors to nearest icosahedron faces) contain either a shared face or
  an adjacent pair of faces.
-/

namespace Tao102dTier1.DodecahedronAlpha

/-- A 5-cycle face of the dodecahedral graph on vertex set `Fin 20`. -/
structure Pentagon where
  v0 : Fin 20
  v1 : Fin 20
  v2 : Fin 20
  v3 : Fin 20
  v4 : Fin 20
deriving DecidableEq, Repr

/-- The 12 pentagonal faces of the 20-vertex dodecahedral graph (Schlegel labeling). -/
def pentagons : List Pentagon :=
  [ ⟨0, 1, 2, 3, 4⟩,
    ⟨0, 1, 6, 10, 5⟩,
    ⟨1, 2, 7, 11, 6⟩,
    ⟨2, 3, 8, 12, 7⟩,
    ⟨3, 4, 9, 13, 8⟩,
    ⟨4, 0, 5, 14, 9⟩,
    ⟨5, 10, 15, 19, 14⟩,
    ⟨6, 11, 16, 15, 10⟩,
    ⟨7, 12, 17, 16, 11⟩,
    ⟨8, 13, 18, 17, 12⟩,
    ⟨9, 14, 19, 18, 13⟩,
    ⟨15, 16, 17, 18, 19⟩ ]

/-- Whether an undirected pair `{u, v}` is an edge of a given pentagon. -/
def pentagonEdge (p : Pentagon) (u v : Fin 20) : Bool :=
  let eqPair (a b : Fin 20) : Bool := (u == a && v == b) || (u == b && v == a)
  eqPair p.v0 p.v1 || eqPair p.v1 p.v2 || eqPair p.v2 p.v3 ||
  eqPair p.v3 p.v4 || eqPair p.v4 p.v0

/-- Adjacency relation of the 20-vertex dodecahedral graph. -/
def adjB (u v : Fin 20) : Bool :=
  pentagons.any (fun p => pentagonEdge p u v)

abbrev Adj (u v : Fin 20) : Prop := adjB u v = true

/-- Indicator (0 or 1) of membership in a Boolean subset `S : Fin 20 -> Bool`. -/
def ind (b : Bool) : Nat := if b then 1 else 0

/-- Number of vertices of `S` in a single pentagon `p`. -/
def pentagonCount (S : Fin 20 → Bool) (p : Pentagon) : Nat :=
  ind (S p.v0) + ind (S p.v1) + ind (S p.v2) + ind (S p.v3) + ind (S p.v4)

/-- Total cardinality of `S` on `Fin 20`. -/
def card (S : Fin 20 → Bool) : Nat :=
  (List.finRange 20).foldl (fun acc v => acc + ind (S v)) 0

/-- Explicit expanded form of `card S` for clean linear arithmetic. -/
def cardExpanded (S : Fin 20 → Bool) : Nat :=
  ind (S 0) + ind (S 1) + ind (S 2) + ind (S 3) + ind (S 4) +
  ind (S 5) + ind (S 6) + ind (S 7) + ind (S 8) + ind (S 9) +
  ind (S 10) + ind (S 11) + ind (S 12) + ind (S 13) + ind (S 14) +
  ind (S 15) + ind (S 16) + ind (S 17) + ind (S 18) + ind (S 19)

theorem card_eq_expanded (S : Fin 20 → Bool) : card S = cardExpanded S := by
  unfold card cardExpanded
  have hlist : List.finRange 20 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] := by
    decide
  rw [hlist]
  simp only [List.foldl]
  omega

/-- Sum of `pentagonCount S p` over all 12 pentagons. -/
def totalPentagonIncidences (S : Fin 20 → Bool) : Nat :=
  pentagons.foldl (fun acc p => acc + pentagonCount S p) 0

/-- A subset `S` is independent if no two vertices in `S` are adjacent in `G`. -/
abbrev IsIndependent (S : Fin 20 → Bool) : Prop :=
  ∀ u v : Fin 20, S u = true → S v = true → ¬ Adj u v

/-- Every vertex of the dodecahedral graph has degree 3 (3-regularity check). -/
def degree (v : Fin 20) : Nat :=
  (List.finRange 20).foldl (fun acc u => acc + ind (adjB v u)) 0

theorem dodecahedron_is_3_regular : ∀ v : Fin 20, degree v = 3 := by
  decide

theorem dodecahedron_adj_symm : ∀ u v : Fin 20, Adj u v → Adj v u := by
  decide

theorem dodecahedron_adj_irrefl : ∀ v : Fin 20, ¬ Adj v v := by
  decide

/-- Number of pentagons containing vertex `v`. -/
def pentagonDeg (v : Fin 20) : Nat :=
  pentagons.foldl (fun acc p =>
    acc + ind (p.v0 == v || p.v1 == v || p.v2 == v || p.v3 == v || p.v4 == v)) 0

theorem each_vertex_in_three_pentagons : ∀ v : Fin 20, pentagonDeg v = 3 := by
  decide

/-- An independent set in a 5-cycle contains at most 2 vertices. -/
theorem c5_indep_le_two (a b c d e : Bool)
    (h01 : ¬(a = true ∧ b = true))
    (h12 : ¬(b = true ∧ c = true))
    (h23 : ¬(c = true ∧ d = true))
    (h34 : ¬(d = true ∧ e = true))
    (h40 : ¬(e = true ∧ a = true)) :
    ind a + ind b + ind c + ind d + ind e ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [ind] at *

/-- Each of the 12 pentagons contains at most 2 vertices of any independent set `S`. -/
theorem pentagon_indep_le_two (S : Fin 20 → Bool) (hInd : IsIndependent S)
    (p : Pentagon) (hp : p ∈ pentagons) :
    pentagonCount S p ≤ 2 := by
  have edgeAdj : ∀ u v, pentagonEdge p u v = true → Adj u v := by
    intro u v he
    unfold Adj adjB
    exact List.any_eq_true.mpr ⟨p, hp, he⟩
  have h01 : ¬(S p.v0 = true ∧ S p.v1 = true) := by
    rintro ⟨h1, h2⟩
    exact hInd p.v0 p.v1 h1 h2 (edgeAdj p.v0 p.v1 (by simp [pentagonEdge]))
  have h12 : ¬(S p.v1 = true ∧ S p.v2 = true) := by
    rintro ⟨h1, h2⟩
    exact hInd p.v1 p.v2 h1 h2 (edgeAdj p.v1 p.v2 (by simp [pentagonEdge]))
  have h23 : ¬(S p.v2 = true ∧ S p.v3 = true) := by
    rintro ⟨h1, h2⟩
    exact hInd p.v2 p.v3 h1 h2 (edgeAdj p.v2 p.v3 (by simp [pentagonEdge]))
  have h34 : ¬(S p.v3 = true ∧ S p.v4 = true) := by
    rintro ⟨h1, h2⟩
    exact hInd p.v3 p.v4 h1 h2 (edgeAdj p.v3 p.v4 (by simp [pentagonEdge]))
  have h40 : ¬(S p.v4 = true ∧ S p.v0 = true) := by
    rintro ⟨h1, h2⟩
    exact hInd p.v4 p.v0 h1 h2 (edgeAdj p.v4 p.v0 (by simp [pentagonEdge]))
  exact c5_indep_le_two (S p.v0) (S p.v1) (S p.v2) (S p.v3) (S p.v4) h01 h12 h23 h34 h40

/-- Double-counting identity: every vertex appears in exactly 3 of the 12 pentagons,
    so `totalPentagonIncidences S = 3 * card S`. -/
theorem double_count_pentagons (S : Fin 20 → Bool) :
    totalPentagonIncidences S = 3 * card S := by
  rw [card_eq_expanded]
  unfold totalPentagonIncidences cardExpanded pentagons pentagonCount
  simp only [List.foldl]
  omega

/-- Main Combinatorial Lemma: `3 * |S| <= 12 * 2 = 24`, hence `|S| <= 8` for every
    independent set `S` of the 20-vertex dodecahedral graph. -/
theorem dodecahedron_alpha_le_eight (S : Fin 20 → Bool) (hInd : IsIndependent S) :
    card S ≤ 8 := by
  have hdc : totalPentagonIncidences S = 3 * card S := double_count_pentagons S
  have hbound : ∀ p ∈ pentagons, pentagonCount S p ≤ 2 := pentagon_indep_le_two S hInd
  have h0 : pentagonCount S ⟨0, 1, 2, 3, 4⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h1 : pentagonCount S ⟨0, 1, 6, 10, 5⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h2 : pentagonCount S ⟨1, 2, 7, 11, 6⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h3 : pentagonCount S ⟨2, 3, 8, 12, 7⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h4 : pentagonCount S ⟨3, 4, 9, 13, 8⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h5 : pentagonCount S ⟨4, 0, 5, 14, 9⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h6 : pentagonCount S ⟨5, 10, 15, 19, 14⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h7 : pentagonCount S ⟨6, 11, 16, 15, 10⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h8 : pentagonCount S ⟨7, 12, 17, 16, 11⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h9 : pentagonCount S ⟨8, 13, 18, 17, 12⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h10 : pentagonCount S ⟨9, 14, 19, 18, 13⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have h11 : pentagonCount S ⟨15, 16, 17, 18, 19⟩ ≤ 2 := hbound _ (by simp [pentagons])
  have hsum : totalPentagonIncidences S ≤ 24 := by
    unfold totalPentagonIncidences pentagons
    simp only [List.foldl]
    omega
  omega

/-- Corollary for N = 12 (and any |S| >= 9): every subset of at least 9 vertices
    (in particular 12 vertices) of the dodecahedral graph contains an adjacent pair. -/
theorem nine_vertices_have_adjacent_pair (S : Fin 20 → Bool) (hCard : card S ≥ 9) :
    ∃ u v : Fin 20, S u = true ∧ S v = true ∧ Adj u v := by
  have hNotInd : ¬ IsIndependent S := by
    intro hInd
    have hle := dodecahedron_alpha_le_eight S hInd
    omega
  by_cases h : (List.finRange 20).any (fun u =>
      (List.finRange 20).any (fun v => S u && S v && adjB u v)) = true
  · obtain ⟨u, _, hu⟩ := List.any_eq_true.mp h
    obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hu
    simp only [Bool.and_eq_true] at hv
    exact ⟨u, v, hv.1.1, hv.1.2, hv.2⟩
  · exfalso
    apply hNotInd
    intro u v hSu hSv hAdj
    apply h
    apply List.any_eq_true.mpr
    refine ⟨u, List.mem_finRange u, ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨v, List.mem_finRange v, ?_⟩
    simp [hSu, hSv, hAdj]

theorem twelve_vertices_have_adjacent_pair (S : Fin 20 → Bool) (hCard : card S ≥ 12) :
    ∃ u v : Fin 20, S u = true ∧ S v = true ∧ Adj u v :=
  nine_vertices_have_adjacent_pair S (by omega)

/-- Sharpness witness: `{0, 2, 8, 9, 10, 11, 17, 19}` is an 8-vertex independent set,
    establishing the exact independence number `alpha(G) = 8`. -/
def indep8 (v : Fin 20) : Bool :=
  v == 0 || v == 2 || v == 8 || v == 9 || v == 10 || v == 11 || v == 17 || v == 19

theorem indep8_is_independent : IsIndependent indep8 := by
  decide

theorem indep8_card : card indep8 = 8 := by
  decide

private def imgSet (f : Fin 12 → Fin 20) (v : Fin 20) : Bool :=
  (List.finRange 12).any (fun i => f i == v)

private theorem count_eq_one_for_val :
    ∀ w : Fin 20, (List.finRange 20).foldl (fun acc v => acc + ind (w == v)) 0 = 1 := by
  decide

private theorem foldl_add_shift {α : Type} (l : List α) (g : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + g x) a = a + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (a + g x), ih (0 + g x)]
    omega

private theorem foldl_congr {α : Type} (l : List α) (g1 g2 : α → Nat)
    (heq : ∀ x, g1 x = g2 x) :
    l.foldl (fun acc x => acc + g1 x) 0 = l.foldl (fun acc x => acc + g2 x) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl, heq x]
    rw [foldl_add_shift xs g1 (0 + g2 x), foldl_add_shift xs g2 (0 + g2 x), ih]

private theorem card_img_eq_twelve (f : Fin 12 → Fin 20) (hinj : ∀ i j, f i = f j → i = j) :
    card (imgSet f) = 12 := by
  have hpoint : ∀ v : Fin 20,
      ind (imgSet f v) = (List.finRange 12).foldl (fun acc i => acc + ind (f i == v)) 0 := by
    intro v
    have hsum : ∀ (l : List (Fin 12)), l.Nodup →
        ind (l.any (fun i => f i == v)) = l.foldl (fun acc i => acc + ind (f i == v)) 0 := by
      intro l hnd
      induction l with
      | nil => simp [ind]
      | cons i is ih =>
        cases hnd with
        | cons hni hnd' =>
          simp only [List.any_cons, List.foldl]
          rw [foldl_add_shift]
          have ih' := ih hnd'
          by_cases hfv : f i = v
          · have hnone : is.any (fun j => f j == v) = false := by
              rw [Bool.eq_false_iff]
              intro htrue
              obtain ⟨j, hj, hfj⟩ := List.any_eq_true.mp htrue
              have heq : f j = v := by simpa using hfj
              have hji : j = i := hinj j i (heq.trans hfv.symm)
              subst hji
              exact hni j hj rfl
            simp [hfv, hnone, ind] at ih' ⊢
            omega
          · have hbeq : (f i == v) = false := by simp [hfv]
            simp [hbeq, ind] at ih' ⊢
            omega
    exact hsum (List.finRange 12) (List.nodup_finRange 12)
  have hswap : ∀ (l1 : List (Fin 20)) (l2 : List (Fin 12)),
      l1.foldl (fun acc v => acc + l2.foldl (fun acc2 i => acc2 + ind (f i == v)) 0) 0 =
      l2.foldl (fun acc i => acc + l1.foldl (fun acc2 v => acc2 + ind (f i == v)) 0) 0 := by
    intro l1 l2
    induction l1 with
    | nil =>
      induction l2 with
      | nil => rfl
      | cons i is ih2 =>
        simp only [List.foldl] at ih2 ⊢
        rw [foldl_add_shift]
        omega
    | cons v vs ih1 =>
      simp only [List.foldl]
      rw [foldl_add_shift vs _ (0 + _), ih1]
      have hdist : ∀ (l : List (Fin 12)),
          l.foldl (fun acc i => acc + (ind (f i == v) + vs.foldl (fun a w => a + ind (f i == w)) 0)) 0 =
          l.foldl (fun acc i => acc + ind (f i == v)) 0 +
          l.foldl (fun acc i => acc + vs.foldl (fun a w => a + ind (f i == w)) 0) 0 := by
        intro l
        induction l with
        | nil => simp
        | cons i is ihl =>
          simp only [List.foldl]
          rw [foldl_add_shift is _ (0 + _), foldl_add_shift is _ (0 + _),
              foldl_add_shift is _ (0 + _), ihl]
          omega
      have hshift_inner : ∀ i : Fin 12,
          vs.foldl (fun a w => a + ind (f i == w)) (0 + ind (f i == v)) =
          ind (f i == v) + vs.foldl (fun a w => a + ind (f i == w)) 0 := by
        intro i
        rw [foldl_add_shift]
        omega
      rw [foldl_congr l2 _ _ hshift_inner, hdist l2]
      omega
  unfold card
  rw [foldl_congr (List.finRange 20) _ _ hpoint, hswap]
  rw [foldl_congr (List.finRange 12) _ (fun _ => 1) (fun i => count_eq_one_for_val (f i))]
  decide

/-- Full Lemma B Combinatorial Pigeonhole Theorem:
    For ANY assignment `f : Fin 12 -> Fin 20` of 12 neighbors to nearest icosahedron faces,
    there exist two distinct neighbors `i ≠ j` whose assigned faces are either identical
    (`f i = f j`) or adjacent in the dodecahedral graph (`Adj (f i) (f j)`). -/
theorem twelve_neighbors_coincident_or_adjacent (f : Fin 12 → Fin 20) :
    ∃ i j : Fin 12, i ≠ j ∧ (f i = f j ∨ Adj (f i) (f j)) := by
  by_cases hdup : (List.finRange 12).any (fun i =>
      (List.finRange 12).any (fun j => (i != j) && (f i == f j))) = true
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hdup
    obtain ⟨j, _, hj⟩ := List.any_eq_true.mp hi
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hj
    exact ⟨i, j, hj.1, Or.inl hj.2⟩
  · have hinj : ∀ i j : Fin 12, f i = f j → i = j := by
      intro i j heq
      by_cases hne : i = j
      · exact hne
      · exfalso
        apply hdup
        apply List.any_eq_true.mpr
        refine ⟨i, List.mem_finRange i, ?_⟩
        apply List.any_eq_true.mpr
        refine ⟨j, List.mem_finRange j, ?_⟩
        simp [hne, heq]
    have hcard : card (imgSet f) = 12 := card_img_eq_twelve f hinj
    obtain ⟨u, v, hu, hv, hadj⟩ := twelve_vertices_have_adjacent_pair (imgSet f) (by omega)
    obtain ⟨i, _, hfi⟩ := List.any_eq_true.mp hu
    obtain ⟨j, _, hfj⟩ := List.any_eq_true.mp hv
    have hfi' : f i = u := by simpa using hfi
    have hfj' : f j = v := by simpa using hfj
    have hij : i ≠ j := by
      intro heq
      subst heq
      have huv : u = v := hfi'.symm.trans hfj'
      subst huv
      exact dodecahedron_adj_irrefl u hadj
    exact ⟨i, j, hij, Or.inr (hfi'.symm ▸ hfj'.symm ▸ hadj)⟩

end Tao102dTier1.DodecahedronAlpha
