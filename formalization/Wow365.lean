module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open SimpleGraph
open scoped BigOperators

namespace Wow365

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every vertex has a selected neighbor, including the selected vertices. -/
def TotalDominating (D : Finset V) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

noncomputable def totalDominationNumber : ℕ :=
  sInf {n | ∃ D : Finset V, TotalDominating G D ∧ D.card = n}

noncomputable def IsLeaf (v : V) : Prop := by
  classical exact G.degree v = 1

noncomputable def IsDegreeTwo (v : V) : Prop := by
  classical exact G.degree v = 2

def IsSupport (v : V) : Prop :=
  ∃ l, G.Adj v l ∧ IsLeaf G l

def IsIsolatedSupport (v : V) : Prop :=
  IsSupport G v ∧ ∀ w, G.Adj v w → ¬ IsSupport G w

/-- The isolated vertices of the subgraph induced by the supports. -/
noncomputable def isolatedSupports : Finset V := by
  classical exact Finset.univ.filter (IsIsolatedSupport G)

/-- Unordered edges of the subgraph induced by degree-two vertices. -/
noncomputable def degreeTwoEdges : Finset (Sym2 V) := by
  classical exact G.edgeFinset.filter (fun e => ∀ v ∈ e, IsDegreeTwo G v)

private theorem leaf_neighbor_unique {l a b : V} (hl : IsLeaf G l)
    (ha : G.Adj l a) (hb : G.Adj l b) : a = b := by
  classical
  by_contra h
  have hs : {a, b} ⊆ G.neighborFinset l := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using ha
    · simpa using hb
  have hc := Finset.card_le_card hs
  change (G.neighborFinset l).card = 1 at hl
  rw [hl] at hc
  simp [h] at hc

private theorem other_neighbor_unique {s l a b : V} (hs : IsDegreeTwo G s)
    (hl : G.Adj s l) (ha : G.Adj s a) (hb : G.Adj s b)
    (hal : a ≠ l) (hbl : b ≠ l) : a = b := by
  classical
  by_contra h
  have hla := Ne.symm hal
  have hlb := Ne.symm hbl
  have hsub : {l, a, b} ⊆ G.neighborFinset s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa using hl
    · simpa using ha
    · simpa using hb
  have hc := Finset.card_le_card hsub
  change (G.neighborFinset s).card = 2 at hs
  rw [hs] at hc
  simp [h, hla, hlb] at hc

private theorem support_mem {D : Finset V} (hD : TotalDominating G D)
    {s : V} (hs : IsSupport G s) : s ∈ D := by
  obtain ⟨l, hsl, hl⟩ := hs
  obtain ⟨w, hw, hlw⟩ := hD l
  rwa [leaf_neighbor_unique G hl hlw hsl.symm] at hw

omit [Fintype V] in
private theorem chosen_edges_bound [DecidableEq V] (S : Finset V) (w : V → V)
    (h : ∀ v ∈ S, w v ∉ S) :
    S.card ≤ (S.image (fun v => s(v, w v))).card := by
  classical
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  change s(a, w a) = s(b, w b) at hab
  have hm : a ∈ s(b, w b) := hab ▸ Sym2.mem_mk_left a (w a)
  rcases Sym2.mem_iff.mp hm with he | he
  · exact he
  · exact (h b hb (he ▸ ha)).elim

/-- Selected leaves outside the isolated support set. -/
noncomputable def selectedLeaves (D : Finset V) : Finset V := by
  classical exact (D \ isolatedSupports G).filter (IsLeaf G)

/-- Selected vertices of degree at least three outside the isolated support set. -/
noncomputable def selectedBranchVertices (D : Finset V) : Finset V := by
  classical exact (D \ isolatedSupports G).filter (fun v => 3 ≤ G.degree v)

private theorem counting_bound_and_rigidity (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D) :
    let count := 3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1
    (count + (selectedLeaves G D).card + 2 * (selectedBranchVertices G D).card ≤
      3 * D.card) ∧
      (count = 3 * D.card →
        (∀ v, IsLeaf G v ∨ IsDegreeTwo G v) ∧ D.card ≤ 2 * (isolatedSupports G).card) := by
  classical
  let I := isolatedSupports G
  let R := D \ I
  have memI {v : V} : v ∈ I ↔ IsIsolatedSupport G v := by simp [I, isolatedSupports]
  have hID : I ⊆ D := fun _ hv => support_mem G hD (memI.mp hv).1
  have hR : R.card + I.card = D.card := Finset.card_sdiff_add_card_eq_card hID
  choose w hwD hwAdj using hD
  -- Choose one crossing edge per unselected vertex and one internal edge per isolated support.
  let C := (Dᶜ : Finset V).image (fun v => s(v, w v))
  let E := I.image (fun v => s(v, w v))
  let outside (e : Sym2 V) := ∀ v ∈ e, v ∉ D
  let F := G.edgeFinset.filter outside
  have hC : (Dᶜ : Finset V).card ≤ C.card :=
    chosen_edges_bound _ w (by intro v _; simpa using hwD v)
  have hE : I.card ≤ E.card :=
    chosen_edges_bound I w (fun v hv hm => (memI.mp hv).2 _ (hwAdj v) (memI.mp hm).1)
  have cEnds {e : Sym2 V} (he : e ∈ C) : (∃ v ∈ e, v ∉ D) ∧ (∃ v ∈ e, v ∈ D) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact ⟨⟨v, Sym2.mem_mk_left .., by simpa using hv⟩, w v, Sym2.mem_mk_right .., hwD v⟩
  have eEnds {e : Sym2 V} (he : e ∈ E) : ∀ v ∈ e, v ∈ D := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact Sym2.forall_mem_pair.mpr ⟨hID hv, hwD v⟩
  have hCE : Disjoint C E := Finset.disjoint_left.mpr fun _ hc he => by
    obtain ⟨v, hv, hn⟩ := (cEnds hc).1
    exact hn (eEnds he v hv)
  have hCEF : Disjoint (C ∪ E) F := Finset.disjoint_left.mpr fun e he hf => by
    have hn := (Finset.mem_filter.mp hf).2
    rcases Finset.mem_union.mp he with hc | he
    · obtain ⟨v, hv, hd⟩ := (cEnds hc).2
      exact hn v hv hd
    · exact hn _ (Sym2.out_fst_mem e) (eEnds he _ (Sym2.out_fst_mem e))
  have hsub : (C ∪ E) ∪ F ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he | hf
    · rcases Finset.mem_union.mp he with hc | hi
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
        simpa using hwAdj v
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
        simpa using hwAdj v
    · exact (Finset.mem_filter.mp hf).1
  have hF : F.card + 1 ≤ R.card := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hCEF, Finset.card_union_of_disjoint hCE] at hc
    have ht := hT.card_edgeFinset
    have hd := Finset.card_compl D
    omega

  -- Partition the degree-two edges by whether they meet the selected set.
  let B := degreeTwoEdges G
  let B₀ := B.filter outside
  let B₁ := B.filter (fun e => ¬ outside e)
  have hB₀sub : B₀ ⊆ F := by
    intro e he
    obtain ⟨hb, ho⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ho⟩
  have hB₀ := Finset.card_le_card hB₀sub
  let R₂ := R.filter (IsDegreeTwo G)
  let RL := R.filter (IsLeaf G)
  let H := selectedBranchVertices G D
  -- Each degree-two vertex in R is incident to at most two edges.
  let U := R₂.biUnion (fun v => G.incidenceFinset v)
  have hU : U.card ≤ 2 * R₂.card := by
    calc
      U.card ≤ ∑ v ∈ R₂, (G.incidenceFinset v).card := Finset.card_biUnion_le
      _ = 2 * R₂.card := by
        rw [Finset.sum_congr rfl (g := fun _ => 2) (fun v hv => by
          rw [G.card_incidenceFinset_eq_degree]
          exact (Finset.mem_filter.mp hv).2)]
        simp [Nat.mul_comm]
  have hRL : R₂.card + RL.card + H.card ≤ R.card := by
    have hd : Disjoint R₂ RL := Finset.disjoint_left.mpr fun v h₂ h₁ => by
      have ha : G.degree v = 2 := (Finset.mem_filter.mp h₂).2
      have hb : G.degree v = 1 := (Finset.mem_filter.mp h₁).2
      omega
    have hdH : Disjoint (R₂ ∪ RL) H := Finset.disjoint_left.mpr fun v hv hh => by
      have hb : 3 ≤ G.degree v := (Finset.mem_filter.mp hh).2
      rcases Finset.mem_union.mp hv with h₂ | h₁
      · have h : G.degree v = 2 := (Finset.mem_filter.mp h₂).2
        omega
      · have h : G.degree v = 1 := (Finset.mem_filter.mp h₁).2
        omega
    rw [← Finset.card_union_of_disjoint hd, ← Finset.card_union_of_disjoint hdH]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
      (Finset.filter_subset ..))
  -- Charge each remaining edge meeting D to its selected support endpoint’s leaf.
  let M := B₁ \ U
  have charge : ∀ e : {e : Sym2 V // e ∈ M}, ∃ l ∈ RL,
      ∃ v t, e.val = s(v, t) ∧ G.Adj l v ∧ G.Adj v t ∧
        IsDegreeTwo G v ∧ t ≠ l := by
    intro edge
    obtain ⟨e, he⟩ := edge
    obtain ⟨hb₁, hu⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hb, ho⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hedge, hdeg⟩ := Finset.mem_filter.mp hb
    have hex : ∃ v ∈ e, v ∈ D := by simpa [outside] using ho
    obtain ⟨v, hv, hvD⟩ := hex
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hv₂ := hdeg v (Sym2.mem_mk_left ..)
    have ht₂ := hdeg t (Sym2.mem_mk_right ..)
    have hvt : G.Adj v t := by simpa using hedge
    have noR (x : V) (hx : x ∈ s(v, t)) (hx₂ : IsDegreeTwo G x) : x ∉ R := by
      intro hr
      apply hu
      refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hr, hx₂⟩, ?_⟩
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨hedge, hx⟩
    have hvI : v ∈ I := by
      by_contra hn
      exact noR v (Sym2.mem_mk_left ..) hv₂ (Finset.mem_sdiff.mpr ⟨hvD, hn⟩)
    have hvi := memI.mp hvI
    have htD : t ∉ D := fun hd => noR t (Sym2.mem_mk_right ..) ht₂
      (Finset.mem_sdiff.mpr ⟨hd, fun hi => hvi.2 t hvt (memI.mp hi).1⟩)
    obtain ⟨l, hvl, hl⟩ := hvi.1
    have htl : t ≠ l := by
      intro heq
      subst t
      have ha : G.degree l = 2 := ht₂
      have hb : G.degree l = 1 := hl
      omega
    have hwl : w v = l :=
      other_neighbor_unique G hv₂ hvt (hwAdj v) hvl
        (fun heq => htD (heq ▸ hwD v)) (Ne.symm htl)
    have hlR : l ∈ R := Finset.mem_sdiff.mpr
      ⟨hwl ▸ hwD v, fun hi => hvi.2 l hvl (memI.mp hi).1⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨hlR, hl⟩, v, t, rfl, hvl.symm, hvt, hv₂, htl⟩
  choose l hl hcharge using charge
  have hM : M.card ≤ RL.card := by
    rw [← Finset.card_attach (s := M)]
    refine Finset.card_le_card_of_injOn l (fun e _ => hl e) ?_
    intro a _ b _ hab
    obtain ⟨sa, ta, ha, hla, hta, hsa, hnal⟩ := hcharge a
    obtain ⟨sb, tb, hb, hlb, htb, _, hnbl⟩ := hcharge b
    rw [← hab] at hlb hnbl
    have hs := leaf_neighbor_unique G (Finset.mem_filter.mp (hl a)).2 hla hlb
    subst sb
    have ht := other_neighbor_unique G hsa hla.symm hta htb hnal hnbl
    exact Subtype.ext (by rw [ha, hb, ht])
  have hB₁U : B₁.card ≤ M.card + U.card := by
    have hc : B₁.card ≤ (M ∪ U).card := Finset.card_le_card (by
      intro e he
      by_cases hu : e ∈ U
      · exact Finset.mem_union_right _ hu
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hu⟩))
    have hu := Finset.card_union_le M U
    omega
  have hB : B₀.card + B₁.card = B.card := by
    dsimp [B₀, B₁]
    rw [Finset.filter_not, Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change (3 * I.card + B.card + 1 + RL.card + 2 * H.card ≤ 3 * D.card) ∧
    (3 * I.card + B.card + 1 = 3 * D.card →
      (∀ v, IsLeaf G v ∨ IsDegreeTwo G v) ∧ D.card ≤ 2 * I.card)
  refine ⟨by omega, ?_⟩
  intro heq
  have hR₂ : R.card ≤ R₂.card := by omega
  have hRall : R₂ = R := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) hR₂
  have hUF : U ⊆ B₁ := by
    have hMzero : M.card = 0 := by omega
    have hBU : B₁ ⊆ U := by
      intro e he
      by_contra hn
      have hm : e ∈ M := Finset.mem_sdiff.mpr ⟨he, hn⟩
      rw [Finset.card_eq_zero.mp hMzero] at hm
      simp at hm
    exact (Finset.eq_of_subset_of_card_le hBU (by omega)).ge
  have hFB : F ⊆ B₀ :=
    (Finset.eq_of_subset_of_card_le hB₀sub (by omega)).ge
  have hAll : G.edgeFinset ⊆ (C ∪ E) ∪ F := by
    have ht := hT.card_edgeFinset
    have hd := Finset.card_compl D
    have hc : ((C ∪ E) ∪ F).card = C.card + E.card + F.card := by
      rw [Finset.card_union_of_disjoint hCEF, Finset.card_union_of_disjoint hCE]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).ge
  have hPartner : ∀ v ∈ R, w v ∈ I ∧ w (w v) = v := by
    intro v hv
    obtain ⟨hvD, hvI⟩ := Finset.mem_sdiff.mp hv
    have hm : s(v, w v) ∈ G.edgeFinset := by simpa using hwAdj v
    rcases Finset.mem_union.mp (hAll hm) with hce | hf
    · rcases Finset.mem_union.mp hce with hc | he
      · obtain ⟨x, hx, hn⟩ := (cEnds hc).1
        rcases Sym2.mem_iff.mp hx with h | h
        · exact (hn (h.symm ▸ hvD)).elim
        · exact (hn (h.symm ▸ hwD v)).elim
      · obtain ⟨x, hx, hpair⟩ := Finset.mem_image.mp he
        rcases Sym2.eq_iff.mp hpair with ⟨heq, _⟩ | ⟨heq, hw⟩
        · exact (hvI (heq ▸ hx)).elim
        · exact ⟨heq ▸ hx, heq ▸ hw⟩
    · exact ((Finset.mem_filter.mp hf).2 v (Sym2.mem_mk_left ..) hvD).elim
  have hRI : R.card ≤ I.card := by
    refine Finset.card_le_card_of_injOn w (fun v hv => (hPartner v hv).1) ?_
    intro x hx y hy hxy
    rw [← (hPartner x hx).2, ← (hPartner y hy).2, hxy]
  refine ⟨?_, by omega⟩
  intro v
  by_cases hv : v ∈ D
  · right
    by_cases hi : v ∈ I
    · have hwR : w v ∈ R := Finset.mem_sdiff.mpr ⟨hwD v,
        fun hm => (memI.mp hi).2 _ (hwAdj v) (memI.mp hm).1⟩
      have hu : s(v, w v) ∈ U := Finset.mem_biUnion.mpr
        ⟨w v, hRall.symm ▸ hwR, by
          rw [G.incidenceFinset_eq_filter]
          exact Finset.mem_filter.mpr ⟨by simpa using hwAdj v, Sym2.mem_mk_right ..⟩⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hUF hu)).1).2 v
        (Sym2.mem_mk_left ..)
    · have hr : v ∈ R := Finset.mem_sdiff.mpr ⟨hv, hi⟩
      exact (Finset.mem_filter.mp (hRall.symm ▸ hr : v ∈ R₂)).2
  · by_cases h₂ : IsDegreeTwo G v
    · exact Or.inr h₂
    left
    have hn : G.neighborFinset v = {w v} := by
      ext x
      rw [Finset.mem_singleton, G.mem_neighborFinset]
      refine ⟨fun hx => ?_, fun h => h.symm ▸ hwAdj v⟩
      have hm : s(v, x) ∈ G.edgeFinset := by simpa using hx
      rcases Finset.mem_union.mp (hAll hm) with hc | hf
      · rcases Finset.mem_union.mp hc with hc | he
        · obtain ⟨a, _, he⟩ := Finset.mem_image.mp hc
          have hav : v = a := by
            have hmem : v ∈ s(a, w a) := he.symm ▸ Sym2.mem_mk_left ..
            rcases Sym2.mem_iff.mp hmem with h | h
            · exact h
            · exact (hv (h.symm ▸ hwD a)).elim
          subst a
          have hmem : x ∈ s(v, w v) := he.symm ▸ Sym2.mem_mk_right ..
          exact (Sym2.mem_iff.mp hmem).resolve_left hx.ne.symm
        · exact (hv (eEnds he v (Sym2.mem_mk_left ..))).elim
      · exact (h₂ ((Finset.mem_filter.mp (Finset.mem_filter.mp (hFB hf)).1).2 v
          (Sym2.mem_mk_left ..))).elim
    change (G.neighborFinset v).card = 1
    simp [hn]

/-- The count charges one extra unit per selected leaf and two per selected branch vertex
outside the isolated support set. -/
theorem totalDominating_bound_with_selected_degrees (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D) :
    3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 +
      (selectedLeaves G D).card + 2 * (selectedBranchVertices G D).card ≤ 3 * D.card :=
  (counting_bound_and_rigidity G hT hD).1

/-- Equality in the counting bound forces every vertex to have degree one or two. -/
theorem degree_one_or_two_of_totalDominating_eq (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D)
    (heq : 3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 = 3 * D.card) :
    ∀ v, IsLeaf G v ∨ IsDegreeTwo G v :=
  ((counting_bound_and_rigidity G hT hD).2 heq).1

/-- At equality each selected vertex outside `I` has a distinct partner in `I`. -/
theorem card_le_twice_isolatedSupports_of_totalDominating_eq (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D)
    (heq : 3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 = 3 * D.card) :
    D.card ≤ 2 * (isolatedSupports G).card :=
  ((counting_bound_and_rigidity G hT hD).2 heq).2

/-- The strengthened inequality in natural numbers for every total dominating set. -/
theorem totalDominating_bound (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D) :
    3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 ≤ 3 * D.card := by
  have h := totalDominating_bound_with_selected_degrees G hT hD
  omega

omit [Fintype V] in
theorem totalDominationNumber_le {D : Finset V} (hD : TotalDominating G D) :
    totalDominationNumber G ≤ D.card := by
  unfold totalDominationNumber
  exact Nat.sInf_le (show D.card ∈ {n | ∃ S : Finset V, TotalDominating G S ∧ S.card = n}
    from ⟨D, hD, rfl⟩)

theorem totalDominationNumber_attained (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    ∃ D : Finset V, TotalDominating G D ∧ D.card = totalDominationNumber G := by
  classical
  have hfull : TotalDominating G Finset.univ := by
    intro v
    have hcard : 1 < Fintype.card V := by omega
    let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨u, hu⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v u
    cases p with
    | nil => exact (hu rfl).elim
    | cons hw _ =>
      exact ⟨_, Finset.mem_univ _, hw⟩
  let sizes : Set ℕ := {n | ∃ D : Finset V, TotalDominating G D ∧ D.card = n}
  have hs : sizes.Nonempty := ⟨_, Finset.univ, hfull, rfl⟩
  exact Nat.sInf_mem hs

theorem stronger (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    ((isolatedSupports G).card : ℚ) + ((degreeTwoEdges G).card + 1) / 3 ≤
      (totalDominationNumber G : ℚ) := by
  obtain ⟨D, hD, hcard⟩ := totalDominationNumber_attained G hT hn
  have h := totalDominating_bound G hT hD
  rw [hcard] at h
  have hq : 3 * ((isolatedSupports G).card : ℚ) + (degreeTwoEdges G).card + 1 ≤
      3 * (totalDominationNumber G : ℚ) := by exact_mod_cast h
  linarith

theorem conjecture365 (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    ((isolatedSupports G).card : ℚ) + (degreeTwoEdges G).card / 3 ≤
      (totalDominationNumber G : ℚ) := by
  have h := stronger G hT hn
  linarith

/-- A finite tree of maximum degree two is isomorphic to a path. -/
theorem path_iso_of_degree_one_or_two (hT : G.IsTree)
    (hdeg : ∀ v, IsLeaf G v ∨ IsDegreeTwo G v) :
    Nonempty (pathGraph (Fintype.card V) ≃g G) := by
  classical
  let P (n : ℕ) := ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ p.length = n
  let n := Nat.findGreatest P (Fintype.card V)
  obtain ⟨a⟩ := hT.connected.nonempty
  have hzero : P 0 := ⟨a, a, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _) hzero
  obtain ⟨u, v, p, hp, hlen⟩ := hn
  have maxPath {x y : V} {q : G.Walk x y} (hq : q.IsPath) : q.length ≤ p.length := by
    rw [hlen]
    exact Nat.le_findGreatest hq.length_lt.le ⟨x, y, q, hq, rfl⟩
  have closedSupport {x y : V} (hx : x ∈ p.support) (hxy : G.Adj x y) :
      y ∈ p.support := by
    by_contra hy
    obtain ⟨i, hi, hip⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases hi0 : i = 0
    · have h : x = u := by simpa [hi0] using hi.symm
      rw [h] at hxy
      have hlong := maxPath (hp.cons (h := hxy.symm) hy)
      simp [Walk.length_cons] at hlong
    by_cases hil : i = p.length
    · have h : x = v := by simpa [hil] using hi.symm
      rw [h] at hxy
      have hy' : y ∉ p.reverse.support := by simpa [Walk.support_reverse] using hy
      have hlong := maxPath (hp.reverse.cons (h := hxy.symm) hy')
      simp [Walk.length_cons] at hlong
    have ha : G.Adj x (p.getVert (i - 1)) := by
      have h := p.adj_getVert_succ (i := i - 1) (by omega)
      rwa [show i - 1 + 1 = i by omega, hi, adj_comm] at h
    have hb : G.Adj x (p.getVert (i + 1)) :=
      hi ▸ p.adj_getVert_succ (by omega)
    have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun he => by
      have he' := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
        (show i + 1 ≤ p.length by omega) he
      omega
    have hy' (j : ℕ) (hj : j ≤ p.length) : y ≠ p.getVert j := by
      intro hyj
      exact hy (Walk.mem_support_iff_exists_getVert.mpr ⟨j, hyj.symm, hj⟩)
    have hsub : {y, p.getVert (i - 1), p.getVert (i + 1)} ⊆ G.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simpa
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] at hc
    · rcases hdeg x with h | h
      · change (G.neighborFinset x).card = 1 at h
        omega
      · change (G.neighborFinset x).card = 2 at h
        omega
    · simpa using hne
    · simp [hy' _ (by omega : i - 1 ≤ p.length), hy' _ (by omega : i + 1 ≤ p.length)]
  have hspan : ∀ x, x ∈ p.support := by
    intro x
    have h := (reachable_iff_reflTransGen (G := G) u x).mp (hT.connected u x)
    induction h with
    | refl => exact p.start_mem_support
    | tail _ hAdj ih => exact closedSupport ih hAdj
  let f : Fin (p.length + 1) → V := fun i => p.getVert i.val
  have hfin (i : Fin (p.length + 1)) : i.val ≤ p.length := by omega
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => Fin.ext (hp.getVert_injOn (hfin i) (hfin j) hij), ?_⟩
    intro x
    obtain ⟨i, hi, hp'⟩ := Walk.mem_support_iff_exists_getVert.mp (hspan x)
    exact ⟨⟨i, by omega⟩, hi⟩
  let e := Equiv.ofBijective f hf
  have hcard : p.length + 1 = Fintype.card V := by
    simpa using Fintype.card_congr e
  let edge (i : Fin p.length) := s(p.getVert i.val, p.getVert (i.val + 1))
  have hinj : Function.Injective edge := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · exact Fin.ext (hp.getVert_injOn (by omega : i.val ≤ p.length)
        (by omega : j.val ≤ p.length) h)
    · have ha := hp.getVert_injOn (by omega : i.val ≤ p.length)
        (by omega : j.val + 1 ≤ p.length) h₁
      have hb := hp.getVert_injOn (by omega : i.val + 1 ≤ p.length)
        (by omega : j.val ≤ p.length) h₂
      omega
  have hall : Finset.univ.image edge = G.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      simpa [edge] using p.adj_getVert_succ i.isLt
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have h := hT.card_edgeFinset
      omega
  suffices Nonempty (pathGraph (p.length + 1) ≃g G) by rwa [hcard] at this
  refine ⟨⟨e, ?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (pathGraph (p.length + 1)).Adj i j
  rw [pathGraph_adj]
  constructor
  · intro hij
    have hm : s(f i, f j) ∈ G.edgeFinset := by simpa using hij
    rw [← hall] at hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    rcases Sym2.eq_iff.mp hk with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      have hea := hp.getVert_injOn (by omega : k.val ≤ p.length) (hfin i) ha
      have heb := hp.getVert_injOn (by omega : k.val + 1 ≤ p.length) (hfin j) hb
      omega
    · right
      have hea := hp.getVert_injOn (by omega : k.val ≤ p.length) (hfin j) ha
      have heb := hp.getVert_injOn (by omega : k.val + 1 ≤ p.length) (hfin i) hb
      omega
  · rintro (h | h)
    · have ha := p.adj_getVert_succ (i := i.val) (by omega)
      simpa [f, h] using ha
    · have ha := p.adj_getVert_succ (i := j.val) (by omega)
      simpa [f, h] using ha.symm

section Isomorphism

variable {W : Type*} [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}

private theorem leaf_two_iso (e : G ≃g K) (v : V) :
    (IsLeaf G v ↔ IsLeaf K (e v)) ∧ (IsDegreeTwo G v ↔ IsDegreeTwo K (e v)) := by
  classical
  have h : (G.neighborFinset v).map e.toEquiv.toEmbedding = K.neighborFinset (e v) := by
    ext w
    rw [Finset.mem_map_equiv, mem_neighborFinset, mem_neighborFinset, ← e.map_rel_iff]
    change K.Adj (e v) (e (e.symm w)) ↔ K.Adj (e v) w
    rw [e.apply_symm_apply]
  have hc := congrArg Finset.card h
  rw [Finset.card_map] at hc
  exact ⟨iff_of_eq (congrArg (· = 1) hc), iff_of_eq (congrArg (· = 2) hc)⟩

private theorem support_iso (e : G ≃g K) (v : V) :
    IsSupport G v ↔ IsSupport K (e v) := by
  unfold IsSupport
  apply e.toEquiv.exists_congr
  intro l
  exact and_congr e.map_rel_iff.symm (leaf_two_iso e l).1

private theorem isolatedSupport_iso (e : G ≃g K) (v : V) :
    IsIsolatedSupport G v ↔ IsIsolatedSupport K (e v) := by
  unfold IsIsolatedSupport
  refine and_congr (support_iso e v) (e.toEquiv.forall_congr fun w => ?_)
  change (G.Adj v w → ¬ IsSupport G w) ↔ (K.Adj (e v) (e w) → ¬ IsSupport K (e w))
  rw [e.map_rel_iff, support_iso e w]

private theorem isoA_le (e : G ≃g K) :
    (isolatedSupports G).card ≤ (isolatedSupports K).card := by
  classical
  apply Finset.card_le_card_of_injOn e
  · intro x
    simp [isolatedSupports, isolatedSupport_iso e x]
  · exact e.injective.injOn

private theorem isoB_le (e : G ≃g K) :
    (degreeTwoEdges G).card ≤ (degreeTwoEdges K).card := by
  classical
  apply Finset.card_le_card_of_injOn (Sym2.map e)
  · intro z
    induction z using Sym2.ind with
    | h x y =>
      simp [degreeTwoEdges, mem_edgeFinset, Sym2.map_mk,
        e.map_rel_iff, ← (leaf_two_iso e x).2, ← (leaf_two_iso e y).2]
  · exact (Sym2.map.injective e.injective).injOn

omit [Fintype V] [Fintype W] in
private theorem isoD (e : G ≃g K) {D : Finset V} (hD : TotalDominating G D) :
    TotalDominating K (D.map e.toEquiv.toEmbedding) := by
  intro v
  obtain ⟨w, hw, ha⟩ := hD (e.symm v)
  refine ⟨e w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
  have h := e.map_rel_iff.mpr ha
  rwa [e.apply_symm_apply] at h

private theorem measurements_iso (e : G ≃g K) :
    (isolatedSupports G).card = (isolatedSupports K).card ∧
    (degreeTwoEdges G).card = (degreeTwoEdges K).card ∧
    totalDominationNumber G = totalDominationNumber K := by
  refine ⟨le_antisymm (isoA_le e) (isoA_le e.symm), le_antisymm (isoB_le e) (isoB_le e.symm), ?_⟩
  unfold totalDominationNumber
  congr 1
  ext n
  constructor
  · rintro ⟨D, hD, hc⟩
    exact ⟨_, isoD e hD, by simpa using hc⟩
  · rintro ⟨D, hD, hc⟩
    exact ⟨_, isoD e.symm hD, by simpa using hc⟩

end Isomorphism

section Paths

local instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => decidable_of_iff _ pathGraph_adj.symm

private def pathDegree {n : ℕ} (v : Fin n) : ℕ :=
  ((pathGraph n).neighborFinset v).card

private theorem pathLeaf {n : ℕ} {v : Fin n} :
    IsLeaf (pathGraph n) v ↔ pathDegree v = 1 := by
  classical
  unfold IsLeaf pathDegree SimpleGraph.degree neighborFinset
  exact iff_of_eq (congrArg (fun inst => (@Set.toFinset _ ((pathGraph n).neighborSet v)
    inst).card = 1) (Subsingleton.elim _ _))

private theorem pathTwo {n : ℕ} {v : Fin n} :
    IsDegreeTwo (pathGraph n) v ↔ pathDegree v = 2 := by
  classical
  unfold IsDegreeTwo pathDegree SimpleGraph.degree neighborFinset
  exact iff_of_eq (congrArg (fun inst => (@Set.toFinset _ ((pathGraph n).neighborSet v)
    inst).card = 2) (Subsingleton.elim _ _))

private def pathSupport {n : ℕ} (v : Fin n) : Prop :=
  ∃ l : Fin n, (pathGraph n).Adj v l ∧ pathDegree l = 1

private def pathIsolated {n : ℕ} (v : Fin n) : Prop :=
  pathSupport v ∧ ∀ w : Fin n, (pathGraph n).Adj v w → ¬ pathSupport w

private instance {n : ℕ} (v : Fin n) : Decidable (pathSupport v) := by
  unfold pathSupport
  infer_instance

private instance {n : ℕ} (v : Fin n) : Decidable (pathIsolated v) := by
  unfold pathIsolated
  infer_instance

private theorem pathSupportsCard (n : ℕ) :
    (isolatedSupports (pathGraph n)).card =
      (Finset.univ.filter fun v : Fin n => pathIsolated v).card := by
  congr 1
  ext v
  simp [isolatedSupports, IsIsolatedSupport, IsSupport, pathIsolated, pathSupport, pathLeaf]

private def pathTwoEdge {n : ℕ} (e : Sym2 (Fin n)) : Prop :=
  ∀ v : Fin n, v ∈ e → pathDegree v = 2

private instance {n : ℕ} (e : Sym2 (Fin n)) : Decidable (pathTwoEdge e) := by
  unfold pathTwoEdge
  infer_instance

private theorem pathEdgesCard (n : ℕ) :
    (degreeTwoEdges (pathGraph n)).card =
      ((pathGraph n).edgeFinset.filter pathTwoEdge).card := by
  congr 1
  ext e
  simp [degreeTwoEdges, pathTwoEdge, pathTwo, mem_edgeFinset]

private theorem path_isTree_of_edgeCard (n : ℕ)
    (hE : (pathGraph (n + 1)).edgeFinset.card = n) : (pathGraph (n + 1)).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨pathGraph_connected n, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hE]
  simp

theorem pathFive_isTree : (pathGraph 5).IsTree :=
  path_isTree_of_edgeCard 4 (by decide)

theorem pathEight_isTree : (pathGraph 8).IsTree :=
  path_isTree_of_edgeCard 7 (by decide)

private theorem pathCertificate {n a b : ℕ} (D : Finset (Fin (n+1)))
    (hn : 2 < n+1)
    (hE : (pathGraph (n+1)).edgeFinset.card = n)
    (hA : (Finset.univ.filter fun v : Fin (n+1) => pathIsolated v).card = a)
    (hB : ((pathGraph (n+1)).edgeFinset.filter pathTwoEdge).card = b)
    (hD : TotalDominating (pathGraph (n+1)) D)
    (hEq : 3 * a + b + 1 = 3 * D.card) :
    (isolatedSupports (pathGraph (n+1))).card = a ∧
      (degreeTwoEdges (pathGraph (n+1))).card = b ∧
      totalDominationNumber (pathGraph (n+1)) = D.card := by
  have hT := path_isTree_of_edgeCard n hE
  rw [← pathSupportsCard] at hA
  rw [← pathEdgesCard] at hB
  obtain ⟨S, hS, hc⟩ := totalDominationNumber_attained _ hT (by simpa using hn)
  have hLower := totalDominating_bound _ hT hS
  have hUpper := totalDominationNumber_le _ hD
  omega

/-- The five-vertex path attains equality. -/
theorem pathFive_measurements :
    (isolatedSupports (pathGraph 5)).card = 2 ∧
    (degreeTwoEdges (pathGraph 5)).card = 2 ∧
    totalDominationNumber (pathGraph 5) = 3 := by
  exact pathCertificate (n := 4) ({1, 2, 3} : Finset (Fin 5))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold TotalDominating; decide) (by decide)

/-- The eight-vertex path also attains equality. -/
theorem pathEight_measurements :
    (isolatedSupports (pathGraph 8)).card = 2 ∧
    (degreeTwoEdges (pathGraph 8)).card = 5 ∧
    totalDominationNumber (pathGraph 8) = 4 := by
  exact pathCertificate (n := 7) ({1, 2, 5, 6} : Finset (Fin 8))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold TotalDominating; decide) (by decide)

/-- An increase in the numerator of the additive term fails on the five-vertex path. -/
theorem additive_optimal {k : ℝ} (hk : 1 < k) :
    (totalDominationNumber (pathGraph 5) : ℝ) <
      ((isolatedSupports (pathGraph 5)).card : ℝ) +
        ((degreeTwoEdges (pathGraph 5)).card + k) / 3 := by
  obtain ⟨hA, hB, hγ⟩ := pathFive_measurements
  rw [hA, hB, hγ]
  norm_num at *
  linarith

private theorem path_degree_formula {n : ℕ} (v : Fin n) :
    pathDegree v = (if v.val = 0 then 0 else 1) + (if v.val + 1 = n then 0 else 1) := by
  have hv := v.isLt
  by_cases h₀ : v.val = 0 <;> by_cases hn : v.val + 1 = n
  · have h : (pathGraph n).neighborFinset v = ∅ := by
      ext w
      simp [pathGraph_adj]
      omega
    simp [pathDegree, h, h₀]
    omega
  · let next : Fin n := ⟨v.val + 1, by omega⟩
    have h : (pathGraph n).neighborFinset v = {next} := by
      ext w
      simp [pathGraph_adj, next, Fin.ext_iff]
      omega
    simp [pathDegree, h, h₀]
    omega
  · let prev : Fin n := ⟨v.val - 1, by omega⟩
    have h : (pathGraph n).neighborFinset v = {prev} := by
      ext w
      have hw := w.isLt
      simp [pathGraph_adj, prev, Fin.ext_iff]
      omega
    simp [pathDegree, h, h₀, hn]
  · let prev : Fin n := ⟨v.val - 1, by omega⟩
    let next : Fin n := ⟨v.val + 1, by omega⟩
    have h : (pathGraph n).neighborFinset v = {prev, next} := by
      ext w
      simp [pathGraph_adj, prev, next, Fin.ext_iff]
      omega
    have hne : prev ≠ next := by simp [Fin.ext_iff, prev, next]
    rw [pathDegree, h, Finset.card_insert_of_notMem (by simpa using hne)]
    simp [h₀, hn]

private theorem path_leaf_or_endpoint {n : ℕ} (v : Fin n) (hv : IsLeaf (pathGraph n) v) :
    v.val = 0 ∨ v.val + 1 = n := by
  rw [pathLeaf, path_degree_formula] at hv
  by_contra! h
  simp [h.1, h.2] at hv

private theorem path_two_iff_interior {n : ℕ} (v : Fin n) :
    IsDegreeTwo (pathGraph n) v ↔ 0 < v.val ∧ v.val + 1 < n := by
  have hv := v.isLt
  rw [pathTwo, path_degree_formula]
  split <;> split <;> omega

private theorem path_isolatedSupports_le_two {n : ℕ} (hn : 2 < n) :
    (isolatedSupports (pathGraph n)).card ≤ 2 := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hleaf : ∀ v ∈ isolatedSupports (pathGraph n),
      ∃ l, (pathGraph n).Adj v l ∧ IsLeaf (pathGraph n) l := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2.1
  choose l hl using fun v : {v // v ∈ isolatedSupports (pathGraph n)} => hleaf v.val v.property
  rw [← Finset.card_attach]
  calc
    _ ≤ ({a, b} : Finset (Fin n)).card := by
      apply Finset.card_le_card_of_injOn l
      · intro v _
        obtain h | h := path_leaf_or_endpoint _ (hl v).2
        · rw [show l v = a from Fin.ext h]
          exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          exact Finset.mem_singleton.mpr (Fin.ext (by dsimp [b]; omega))
      · intro v _ w _ hvw
        exact Subtype.ext (leaf_neighbor_unique _ (hl v).2 (hl v).1.symm
          (hvw ▸ (hl w).1.symm))
    _ ≤ 2 := by simpa using Finset.card_insert_le a ({b} : Finset (Fin n))

private theorem path_degreeTwoEdges_card {n : ℕ} (hn : 2 < n) :
    (degreeTwoEdges (pathGraph n)).card = n - 3 := by
  classical
  let left (k : Fin (n - 3)) : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  let right (k : Fin (n - 3)) : Fin n := ⟨k.val + 2, by have := k.isLt; omega⟩
  let edge (k : Fin (n - 3)) := s(left k, right k)
  have hInj : Function.Injective edge := by
    intro i j h
    rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · exact Fin.ext (by have := congrArg Fin.val h₁; dsimp [left] at this; omega)
    · have ha := congrArg Fin.val h₁
      have hb := congrArg Fin.val h₂
      dsimp [left, right] at ha hb
      omega
  have hEq : degreeTwoEdges (pathGraph n) = Finset.univ.image edge := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [degreeTwoEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
        Sym2.forall_mem_pair, pathGraph_adj, path_two_iff_interior,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h | h, ⟨hx, hxx⟩, hy, hyy⟩
        · let k : Fin (n - 3) := ⟨x.val - 1, by omega⟩
          exact ⟨k, Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp [left, k]; omega),
            Fin.ext (by dsimp [right, k]; omega)⟩)⟩
        · let k : Fin (n - 3) := ⟨y.val - 1, by omega⟩
          exact ⟨k, Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp [left, k]; omega),
            Fin.ext (by dsimp [right, k]; omega)⟩)⟩
      · rintro ⟨k, hk⟩
        have hk' := k.isLt
        rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          dsimp [left, right] <;> omega
  rw [hEq, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]

end Paths

/-- Rational equality holds precisely for the five- and eight-vertex paths. -/
theorem stronger_eq_iff (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    (((isolatedSupports G).card : ℚ) + ((degreeTwoEdges G).card + 1) / 3 =
      (totalDominationNumber G : ℚ)) ↔
      Nonempty (G ≃g pathGraph 5) ∨ Nonempty (G ≃g pathGraph 8) := by
  constructor
  · intro h
    obtain ⟨D, hD, hcard⟩ := totalDominationNumber_attained G hT hn
    have hq : 3 * ((isolatedSupports G).card : ℚ) + (degreeTwoEdges G).card + 1 =
        3 * (D.card : ℚ) := by rw [hcard]; linarith
    have heq : 3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 =
        3 * D.card := by exact_mod_cast hq
    have hdeg := degree_one_or_two_of_totalDominating_eq G hT hD heq
    obtain ⟨e⟩ := path_iso_of_degree_one_or_two G hT hdeg
    obtain ⟨ha, hb, _⟩ := measurements_iso e
    have hA := path_isolatedSupports_le_two hn
    have hB := path_degreeTwoEdges_card hn
    have hDmax := card_le_twice_isolatedSupports_of_totalDominating_eq G hT hD heq
    have hs : Fintype.card V = 5 ∨ Fintype.card V = 8 := by omega
    rcases hs with hs | hs
    · left
      rw [hs] at e
      exact ⟨e.symm⟩
    · right
      rw [hs] at e
      exact ⟨e.symm⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      obtain ⟨ha, hb, hc⟩ := measurements_iso e
      obtain ⟨hA, hB, hD⟩ := pathFive_measurements
      rw [ha, hb, hc, hA, hB, hD]
      norm_num
    · obtain ⟨e⟩ := h
      obtain ⟨ha, hb, hc⟩ := measurements_iso e
      obtain ⟨hA, hB, hD⟩ := pathEight_measurements
      rw [ha, hb, hc, hA, hB, hD]
      norm_num

section Arms

/-- The outer `none` is the center, `some none` its leaf, and the remaining
vertices are indexed by arm and position from the center. -/
abbrev ArmVertex (m : ℕ) := Option (Option (Fin m × Fin 5))

def arm {m : ℕ} (i : Fin m) (k : Fin 5) : ArmVertex m := some (some (i, k))

def parent {m : ℕ} : Option (Fin m × Fin 5) → ArmVertex m
  | none => none
  | some (i, k) =>
    match k.val with
    | 0 => none
    | 1 => arm i 0
    | 2 => arm i 1
    | 3 => arm i 2
    | _ => arm i 3

private def depth {m : ℕ} : ArmVertex m → ℕ
  | none => 0
  | some none => 1
  | some (some (_, k)) => k.val + 1

private theorem parent_depth {m : ℕ} (x : Option (Fin m × Fin 5)) :
    depth (parent x) + 1 = depth (some x) := by
  rcases x with - | ⟨i, k⟩
  · rfl
  · fin_cases k <;> rfl

/-- Adjacency joins each noncenter vertex to its parent. -/
def armAdjacent {m : ℕ} (v w : ArmVertex m) : Prop :=
  (∃ x, v = some x ∧ w = parent x) ∨ (∃ x, w = some x ∧ v = parent x)

/-- The parent relation produces no loops. -/
theorem armAdjacent_irrefl {m : ℕ} (v : ArmVertex m) : ¬ armAdjacent v v := by
  rintro (⟨x, rfl, h⟩ | ⟨x, rfl, h⟩) <;>
    have hd := parent_depth x <;>
    have he := congrArg depth h <;> omega

/-- A center with one leaf and `m` arms of length five. -/
def armTree (m : ℕ) : SimpleGraph (ArmVertex m) where
  Adj := armAdjacent
  symm.symm _ _ := Or.symm
  loopless := ⟨armAdjacent_irrefl⟩

private theorem arm_adj {m : ℕ} {v w : ArmVertex m} :
    (armTree m).Adj v w ↔
      (∃ x, v = some x ∧ w = parent x) ∨
      (∃ x, w = some x ∧ v = parent x) := Iff.rfl

private theorem parent_adj {m : ℕ} (x : Option (Fin m × Fin 5)) :
    (armTree m).Adj (some x) (parent x) := Or.inl ⟨x, rfl, rfl⟩

private def armEdge {m : ℕ} (x : Option (Fin m × Fin 5)) : Sym2 (ArmVertex m) :=
  s(some x, parent x)

private theorem armEdge_injective (m : ℕ) : Function.Injective (@armEdge m) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Option.some.inj h.1
  · have hx := parent_depth x
    have hy := parent_depth y
    have h₁ := congrArg depth h.1
    have h₂ := congrArg depth h.2
    omega

private theorem arm_edgeFinset (m : ℕ) [Fintype (armTree m).edgeSet] :
    (armTree m).edgeFinset = Finset.univ.image armEdge := by
  classical
  ext e
  induction e using Sym2.ind with
  | h v w =>
    simp only [mem_edgeFinset, mem_edgeSet, arm_adj, Finset.mem_image, Finset.mem_univ,
      true_and, armEdge, Sym2.eq_iff]
    aesop

theorem armTree_isTree (m : ℕ) : (armTree m).IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨none, ?_⟩, ?_⟩
  · suffices ∀ n (v : ArmVertex m), depth v = n → (armTree m).Reachable none v by
      exact fun v => this (depth v) v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_ | x) hv
      · exact Reachable.rfl
      · have hd := parent_depth x
        exact (ih (depth (parent x)) (by omega) _ rfl).trans (parent_adj x).symm.reachable
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, arm_edgeFinset,
      Finset.card_image_of_injective _ (armEdge_injective m), Finset.card_univ]
    simp

private def armAt {m : ℕ} (k : Fin 5) : Fin m ↪ ArmVertex m where
  toFun i := arm i k
  inj' := by intro i j h; simpa [arm] using h

private theorem armAt_apply {m : ℕ} (k : Fin 5) (i : Fin m) :
    armAt k i = arm i k := rfl

private def armNeighbors {m : ℕ} : ArmVertex m → Finset (ArmVertex m)
  | none => insert (some none) (Finset.univ.map (armAt 0))
  | some none => {none}
  | some (some (i, k)) =>
    match k.val with
    | 0 => {none, arm i 1}
    | 1 => {arm i 0, arm i 2}
    | 2 => {arm i 1, arm i 3}
    | 3 => {arm i 2, arm i 4}
    | _ => {arm i 3}

private theorem arm_neighborFinset (m : ℕ) (v : ArmVertex m)
    [Fintype ((armTree m).neighborSet v)] :
    (armTree m).neighborFinset v = armNeighbors v := by
  classical
  ext w
  rw [mem_neighborFinset, arm_adj]
  rcases v with - | - | ⟨i, k⟩ <;> rcases w with - | - | ⟨j, l⟩ <;>
    simp only [reduceCtorEq, Option.some.injEq, false_and, exists_false, false_or, or_false,
      exists_eq_left'] <;>
    (try fin_cases k) <;> (try fin_cases l) <;>
    simp +decide [parent, armNeighbors, arm, armAt] <;> aesop

private theorem arm_leaf (m : ℕ) (hm : 2 ≤ m) (v : ArmVertex m) :
    IsLeaf (armTree m) v ↔ v = some none ∨ ∃ i, v = arm i 4 := by
  classical
  unfold IsLeaf SimpleGraph.degree
  rw [arm_neighborFinset]
  rcases v with - | - | ⟨i, k⟩
  · simp [armNeighbors, armAt, arm]
    omega
  · simp [armNeighbors]
  · fin_cases k <;> simp +decide [armNeighbors, arm]

private theorem arm_two (m : ℕ) (hm : 2 ≤ m) (v : ArmVertex m) :
    IsDegreeTwo (armTree m) v ↔ ∃ i, ∃ k : Fin 5, k.val < 4 ∧ v = arm i k := by
  classical
  unfold IsDegreeTwo SimpleGraph.degree
  rw [arm_neighborFinset]
  rcases v with - | - | ⟨i, k⟩
  · simp [armNeighbors, armAt, arm]
    omega
  · simp [armNeighbors, arm]
  · fin_cases k <;> simp +decide [armNeighbors, arm]

private theorem arm_support (m : ℕ) (hm : 2 ≤ m) (v : ArmVertex m) :
    IsSupport (armTree m) v ↔ v = none ∨ ∃ i, v = arm i 3 := by
  classical
  have leafAdj (i : Fin m) : (armTree m).Adj (arm i 4) v ↔ v = arm i 3 := by
    rw [← mem_neighborFinset, arm_neighborFinset]
    exact Finset.mem_singleton
  have centerLeafAdj : (armTree m).Adj (some none) v ↔ v = none := by
    rw [← mem_neighborFinset, arm_neighborFinset]
    exact Finset.mem_singleton
  constructor
  · rintro ⟨l, hl, hleaf⟩
    rcases (arm_leaf m hm l).mp hleaf with rfl | ⟨i, rfl⟩
    · exact Or.inl (centerLeafAdj.mp hl.symm)
    · exact Or.inr ⟨i, (leafAdj i).mp hl.symm⟩
  · rintro (h | ⟨i, h⟩)
    · exact ⟨some none, (centerLeafAdj.mpr h).symm, (arm_leaf m hm _).mpr (Or.inl rfl)⟩
    · exact ⟨arm i 4, ((leafAdj i).mpr h).symm, (arm_leaf m hm _).mpr (Or.inr ⟨i, rfl⟩)⟩

private theorem arm_isolated (m : ℕ) (hm : 2 ≤ m) (v : ArmVertex m) :
    IsIsolatedSupport (armTree m) v ↔ v = none ∨ ∃ i, v = arm i 3 := by
  classical
  rw [← arm_support m hm v]
  refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
  rw [arm_support m hm v] at hv
  intro w hw hs
  rw [← mem_neighborFinset, arm_neighborFinset] at hw
  rw [arm_support m hm w] at hs
  rcases hv with rfl | ⟨i, rfl⟩ <;> rcases hs with rfl | ⟨j, rfl⟩ <;>
    simp +decide [armNeighbors, armAt, arm] at hw

private theorem arm_A (m : ℕ) (hm : 2 ≤ m) :
    (isolatedSupports (armTree m)).card = m + 1 := by
  classical
  have h : isolatedSupports (armTree m) = insert none (Finset.univ.map (armAt 3)) := by
    ext v
    simp [isolatedSupports, arm_isolated m hm, armAt_apply, eq_comm]
  rw [h, Finset.card_insert_of_notMem]
  · simp
  · simp [armAt, arm]

private theorem arm_B (m : ℕ) (hm : 2 ≤ m) :
    (degreeTwoEdges (armTree m)).card = 3 * m := by
  classical
  let S : Finset (Fin m × Fin 5) := Finset.univ ×ˢ {1, 2, 3}
  let f : Fin m × Fin 5 → Sym2 (ArmVertex m) := fun x => armEdge (some x)
  have hf {x : Option (Fin m × Fin 5)} :
      (∀ v ∈ armEdge x, IsDegreeTwo (armTree m) v) ↔ ∃ y ∈ S, x = some y := by
    rw [armEdge, Sym2.forall_mem_pair]
    rcases x with - | ⟨i, k⟩
    · simp [arm_two m hm, parent, arm]
    · fin_cases k <;>
        simp +decide [arm_two m hm, S, parent, arm]
  have h : degreeTwoEdges (armTree m) = S.image f := by
    ext e
    simp only [degreeTwoEdges, Finset.mem_filter, arm_edgeFinset, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, _, rfl⟩, hx⟩
      obtain ⟨y, hy, rfl⟩ := hf.mp hx
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨some y, Finset.mem_univ _, rfl⟩, hf.mpr ⟨y, hy, rfl⟩⟩
  rw [h, Finset.card_image_of_injective _ (fun _ _ hxy =>
    Option.some.inj (armEdge_injective m hxy))]
  have hlevels : ({1, 2, 3} : Finset (Fin 5)).card = 3 := by decide
  simp [S, Finset.card_product, hlevels, Nat.mul_comm]

private def armSelected (m : ℕ) : Finset (ArmVertex m) :=
  insert none (insert (some none) (Finset.univ.map (armAt 2) ∪ Finset.univ.map (armAt 3)))

private theorem armSelected_card (m : ℕ) : (armSelected m).card = 2 * m + 2 := by
  have hd : Disjoint (Finset.univ.map (armAt (m := m) 2)) (Finset.univ.map (armAt 3)) := by
    simp +decide [Finset.disjoint_left, armAt, arm]
  unfold armSelected
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint hd]
  · simp
    omega
  · simp [armAt, arm]
  · simp [armAt, arm]

private theorem armSelected_total (m : ℕ) : TotalDominating (armTree m) (armSelected m) := by
  classical
  intro v
  have hw (w : ArmVertex m) :
      w ∈ (armTree m).neighborFinset v → w ∈ armSelected m →
        ∃ x ∈ armSelected m, (armTree m).Adj v x :=
    fun ha hs => ⟨w, hs, (mem_neighborFinset _ _ _).mp ha⟩
  rcases v with - | - | ⟨i, k⟩
  · apply hw (some none) <;> simp [arm_neighborFinset, armNeighbors, armSelected]
  · apply hw none <;> simp [arm_neighborFinset, armNeighbors, armSelected]
  · fin_cases k
    · apply hw none <;> simp [arm_neighborFinset, armNeighbors, armSelected]
    · apply hw (arm i 2) <;> simp [arm_neighborFinset, armNeighbors, armSelected, armAt_apply]
    · apply hw (arm i 3) <;> simp [arm_neighborFinset, armNeighbors, armSelected, armAt_apply]
    · apply hw (arm i 2) <;> simp [arm_neighborFinset, armNeighbors, armSelected, armAt_apply]
    · apply hw (arm i 3) <;> simp [arm_neighborFinset, armNeighbors, armSelected, armAt_apply]

theorem armTree_measurements {m : ℕ} (hm : 2 ≤ m) :
    (isolatedSupports (armTree m)).card = m + 1 ∧
    (degreeTwoEdges (armTree m)).card = 3 * m ∧
    totalDominationNumber (armTree m) = 2 * m + 2 := by
  have hA := arm_A m hm
  have hB := arm_B m hm
  have ht := armTree_isTree m
  have hn : 2 < Fintype.card (ArmVertex m) := by simp [ArmVertex]; omega
  obtain ⟨D, hD, hc⟩ := totalDominationNumber_attained _ ht hn
  have hlo := totalDominating_bound _ ht hD
  have hhi := totalDominationNumber_le _ (armSelected_total m)
  rw [armSelected_card] at hhi
  exact ⟨hA, hB, by omega⟩

/-- Every real coefficient greater than one third fails on an arm tree. -/
theorem coefficient_optimal {q : ℝ} (hq : 1 / 3 < q) :
    ∃ m : ℕ, 2 ≤ m ∧
      (totalDominationNumber (armTree m) : ℝ) <
        ((isolatedSupports (armTree m)).card : ℝ) +
          q * (degreeTwoEdges (armTree m)).card := by
  have hp : 0 < 3 * q - 1 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (1 / (3 * q - 1)))
  have hm' : 1 < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hn : 2 ≤ m := by exact_mod_cast hm'
  have hdiv : 1 / (3 * q - 1) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hmul := (div_lt_iff₀ hp).mp hdiv
  obtain ⟨hA, hB, hγ⟩ := armTree_measurements hn
  refine ⟨m, hn, ?_⟩
  rw [hA, hB, hγ]
  push_cast
  nlinarith

end Arms

#print axioms totalDominating_bound
#print axioms totalDominationNumber_le
#print axioms totalDominationNumber_attained
#print axioms stronger
#print axioms conjecture365

end Wow365
