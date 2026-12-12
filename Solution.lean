module

public import WOWII137

@[expose] public section

/-!
# Proved Solution: Written on the Wall II, Conjecture 137

This module connects `WOWII137.conjecture137` to its kernel-verified proof in `WOWII137.Proof`.
-/

open SimpleGraph

theorem WOWII137.conjecture137 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected) :
    (4 : ℝ) / WOWII137.pathCoverNumber Gᶜ ≤ WOWII137.path G :=
  WOWII137.conjecture137_proof G h
