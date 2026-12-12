module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat

/-!
# Advertised Statement: Written on the Wall II, Conjecture 137

For every finite simple connected graph $G$ on $n \ge 2$ vertices,
$$\frac{4}{p(\overline{G})} \le \mathrm{path}(G),$$
where $\mathrm{path}(G)$ is the number of vertices in a largest induced path of $G$ and
$p(\overline{G})$ is the path covering number of the complement graph $\overline{G}$.

*Source:* E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 137),
and Google DeepMind `formal-conjectures` commit `9c07ad104a66d835e6318480010d5c17f940adec`
(`FormalConjectures.WrittenOnTheWallII.GraphConjecture137`).
-/

@[expose] public section

namespace WOWII137

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: the number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

theorem conjecture137 [Nontrivial α] (G : SimpleGraph α) (h : G.Connected) :
    (4 : ℝ) / WOWII137.pathCoverNumber Gᶜ ≤ WOWII137.path G := by
  sorry

end WOWII137
