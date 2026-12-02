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

/-- Selected leaves outside the isolated support set. -/
noncomputable def selectedLeaves (D : Finset V) : Finset V := by
  classical exact (D \ isolatedSupports G).filter (IsLeaf G)

/-- Selected vertices of degree at least three outside the isolated support set. -/
noncomputable def selectedBranchVertices (D : Finset V) : Finset V := by
  classical exact (D \ isolatedSupports G).filter (fun v => 3 ≤ G.degree v)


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


theorem conjecture365 (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    ((isolatedSupports G).card : ℚ) + (degreeTwoEdges G).card / 3 ≤
      (totalDominationNumber G : ℚ) := by
  sorry

theorem stronger (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    ((isolatedSupports G).card : ℚ) + ((degreeTwoEdges G).card + 1) / 3 ≤
      (totalDominationNumber G : ℚ) := by
  sorry

theorem stronger_eq_iff (hT : G.IsTree) (hn : 2 < Fintype.card V) :
    (((isolatedSupports G).card : ℚ) + ((degreeTwoEdges G).card + 1) / 3 =
      (totalDominationNumber G : ℚ)) ↔
      Nonempty (G ≃g pathGraph 5) ∨ Nonempty (G ≃g pathGraph 8) := by
  sorry

theorem coefficient_optimal {q : ℝ} (hq : 1 / 3 < q) :
    ∃ m : ℕ, 2 ≤ m ∧
      (totalDominationNumber (armTree m) : ℝ) <
        ((isolatedSupports (armTree m)).card : ℝ) +
          q * (degreeTwoEdges (armTree m)).card := by
  sorry

theorem additive_optimal {k : ℝ} (hk : 1 < k) :
    (totalDominationNumber (pathGraph 5) : ℝ) <
      ((isolatedSupports (pathGraph 5)).card : ℝ) +
        ((degreeTwoEdges (pathGraph 5)).card + k) / 3 := by
  sorry

theorem totalDominating_bound_with_selected_degrees (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D) :
    3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 +
      (selectedLeaves G D).card + 2 * (selectedBranchVertices G D).card ≤ 3 * D.card := by
  sorry

theorem degree_one_or_two_of_totalDominating_eq (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D)
    (heq : 3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 = 3 * D.card) :
    ∀ v, IsLeaf G v ∨ IsDegreeTwo G v := by
  sorry

theorem card_le_twice_isolatedSupports_of_totalDominating_eq (hT : G.IsTree) {D : Finset V}
    (hD : TotalDominating G D)
    (heq : 3 * (isolatedSupports G).card + (degreeTwoEdges G).card + 1 = 3 * D.card) :
    D.card ≤ 2 * (isolatedSupports G).card := by
  sorry

theorem armTree_isTree (m : ℕ) : (armTree m).IsTree := by
  sorry

theorem armTree_measurements {m : ℕ} (hm : 2 ≤ m) :
    (isolatedSupports (armTree m)).card = m + 1 ∧
    (degreeTwoEdges (armTree m)).card = 3 * m ∧
    totalDominationNumber (armTree m) = 2 * m + 2 := by
  sorry

end Wow365
