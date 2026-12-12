module

public import WOWII137.Defs

/-!
# Proof of Written on the Wall II, Conjecture 137 (via Seinsche's Theorem)

We prove `conjecture137`: for every finite connected graph `G` on `n ≥ 2` vertices,
`4 / pathCoverNumber Gᶜ ≤ path G`.

1. Since `G` is connected and nontrivial, `G` has an edge, giving `2 ≤ path G`.
2. Every nonempty graph has `1 ≤ pathCoverNumber Gᶜ`.
3. If `2 ≤ pathCoverNumber Gᶜ`, then `4 / pathCoverNumber Gᶜ ≤ 2 ≤ path G`.
4. If `pathCoverNumber Gᶜ = 1`, then `Gᶜ` has a Hamiltonian path, so `Gᶜ` is connected.
5. By **Seinsche's Theorem (1974)**, every finite nontrivial graph `G` with both `G` and `Gᶜ`
   connected contains an induced `P₄`, whence `4 ≤ path G`.
-/

@[expose] public section

namespace WOWII137

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An explicit induced path witnesses a lower bound for `WOWII137.path`. -/
private lemma length_le_path_of_isInducedPath (G : SimpleGraph α) (l : List α)
    (hl : isInducedPath G l) : l.length ≤ WOWII137.path G := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α =>
    ∃ vertices : List α, vertices.toFinset = s ∧ isInducedPath G vertices)
  have hmem : l.toFinset ∈ inducedPaths :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => simp [hmaximum] at hle
  | coe maximum =>
      rw [hmaximum] at hle
      have hleNat : l.toFinset.card ≤ maximum := WithBot.coe_le_coe.mp hle
      simpa [hmaximum, Option.getD] using hleNat

/-- Four vertices `a, b, c, d` forming an induced `P₄` (`a-b-c-d` with no chords) yield
`isInducedPath G [a, b, c, d]`. -/
private lemma isInducedPath_four (G : SimpleGraph α) {a b c d : α}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬G.Adj a c) (hnad : ¬G.Adj a d) (hnbd : ¬G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    isInducedPath G [a, b, c, d] := by
  refine ⟨?_, ?_⟩
  · simp [hab.ne, hac, had, hbc.ne, hbd, hcd.ne]
  · intro i j
    have hnca : ¬G.Adj c a := fun h => hnac h.symm
    have hnda : ¬G.Adj d a := fun h => hnad h.symm
    have hndb : ¬G.Adj d b := fun h => hnbd h.symm
    fin_cases i <;> fin_cases j <;>
      simp [hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hnac, hnca, hnad, hnda, hnbd, hndb]

/-- Direct helper using `q.dropUntil` on a walk from `v` to `x ≠ v`. -/
private lemma exists_adj_reachable_in_del {β : Type*} [DecidableEq β] {G : SimpleGraph β}
    {v x : β} (hxv : x ≠ v) (hreach : G.Reachable v x) :
    ∃ y : {w : β // w ≠ v}, G.Adj v y.1 ∧ (G.induce {w : β | w ≠ v}).Reachable y ⟨x, hxv⟩ := by
  obtain ⟨p⟩ := hreach
  -- Strong induction on `p.length`!
  suffices hsuff : ∀ n : ℕ, ∀ (p : G.Walk v x), p.length ≤ n →
      ∃ y : {w : β // w ≠ v}, G.Adj v y.1 ∧ (G.induce {w : β | w ≠ v}).Reachable y ⟨x, hxv⟩ from
    hsuff p.length p le_rfl
  intro n
  induction n with
  | zero =>
    intro p hp
    cases p with
    | nil => exact (hxv rfl).elim
    | cons _ _ => simp at hp
  | succ n ih =>
    intro p hp
    cases p with
    | nil => exact (hxv rfl).elim
    | @cons _ w _ hvw q =>
      by_cases hvq : v ∈ q.support
      · let q' : G.Walk v x := q.dropUntil v hvq
        have hlen : q'.length ≤ n := by
          have h1 : q'.length ≤ q.length := SimpleGraph.Walk.length_dropUntil_le_length q hvq
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega
        exact ih q' hlen
      · have hwv : w ≠ v := fun h => hvq (h ▸ SimpleGraph.Walk.start_mem_support q)
        refine ⟨⟨w, hwv⟩, hvw, ?_⟩
        have hind : ∀ {a b : β} (r : G.Walk a b), v ∉ r.support →
            ∀ (ha : a ≠ v) (hb : b ≠ v),
              (G.induce {t : β | t ≠ v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b r hr ha hb
          induction r with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ a₃ h₁₂ r' ihr =>
            have hr' : v ∉ r'.support := fun h => hr (List.mem_cons_of_mem _ h)
            have ha₂ : a₂ ≠ v := fun h => hr' (h ▸ SimpleGraph.Walk.start_mem_support r')
            exact (SimpleGraph.Adj.reachable (G := G.induce {t : β | t ≠ v})
              (u := ⟨a₁, ha⟩) (v := ⟨a₂, ha₂⟩) h₁₂).trans (ihr hr' ha₂ hb)
        exact hind q hvq hwv hxv

/-- Along any walk in `H` from a vertex satisfying `P` to a vertex violating `P`, there is an edge
`(a, b)` with `P a` and `¬P b` (and `a, b` reachable from the start). -/
private lemma exists_boundary_edge_of_walk {γ : Type*} {H : SimpleGraph γ} (P : γ → Prop)
    {s t : γ} (hs : P s) (ht : ¬P t) (p : H.Walk s t) :
    ∃ a b : γ, H.Adj a b ∧ P a ∧ ¬P b ∧ H.Reachable s a ∧ H.Reachable s b := by
  classical
  induction p with
  | nil => exact (ht hs).elim
  | @cons u w z huw q ih =>
    by_cases hPw : P w
    · obtain ⟨a, b, hab, hPa, hPb, hra, hrb⟩ := ih hPw ht
      exact ⟨a, b, hab, hPa, hPb, (SimpleGraph.Adj.reachable huw).trans hra,
        (SimpleGraph.Adj.reachable huw).trans hrb⟩
    · exact ⟨u, w, huw, hs, hPw, SimpleGraph.Reachable.refl u, SimpleGraph.Adj.reachable huw⟩

/-- Core Seinsche step: if both `G` and `Gᶜ` are connected on a nontrivial finite type, and `G - v`
is disconnected, then `G` contains an induced `P₄`. -/
private lemma exists_induced_P4_of_del_disconnected {β : Type*} [Fintype β] [DecidableEq β]
    [Nontrivial β] (G : SimpleGraph β) (hG : G.Connected) (hGc : Gᶜ.Connected)
    {v : β} (hdisc : ¬(G.induce {w : β | w ≠ v}).Connected) :
    ∃ a b c d : β, isInducedPath G [a, b, c, d] := by
  classical
  let H := G.induce {w : β | w ≠ v}
  -- Step 1: `v` has a non-neighbor `x ≠ v` (since `Gᶜ` is connected and `β` is nontrivial)
  obtain ⟨u₀, hu₀⟩ := exists_ne v
  obtain ⟨p₀⟩ := hGc.preconnected v u₀
  have hex_nadj : ∃ x : β, x ≠ v ∧ ¬G.Adj v x := by
    cases p₀ with
    | nil => exact (hu₀ rfl).elim
    | @cons _ w _ hvw _ => exact ⟨w, hvw.1.symm, hvw.2⟩
  obtain ⟨x, hxv, hnvx⟩ := hex_nadj
  let x' : {w : β // w ≠ v} := ⟨x, hxv⟩
  -- Step 2: `v` has a neighbor `y'` in `x'`'s connected component of `H`
  obtain ⟨y', hvy', hryx⟩ := exists_adj_reachable_in_del hxv (hG.preconnected v x)
  have hryx_copy : H.Reachable y' x' := hryx
  obtain ⟨q⟩ := hryx_copy
  obtain ⟨a', b', hab', hva', hnvb', hra', hrb'⟩ :=
    exists_boundary_edge_of_walk (fun t : {w : β // w ≠ v} => G.Adj v t.1) hvy' hnvx q
  have hra_x : H.Reachable x' a' := (SimpleGraph.Reachable.symm hryx).trans hra'
  have hrb_x : H.Reachable x' b' := (SimpleGraph.Reachable.symm hryx).trans hrb'
  -- Step 3: Since `H` is disconnected and nonempty (`x'`), there is `z'` not reachable from `x'` in `H`
  have hex_z : ∃ z' : {w : β // w ≠ v}, ¬H.Reachable x' z' := by
    by_contra hall
    push Not at hall
    apply hdisc
    exact @SimpleGraph.Connected.mk _ H (fun u w => (hall u).symm.trans (hall w)) ⟨x'⟩
  obtain ⟨z', hnz'⟩ := hex_z
  -- Step 4: `v` has a neighbor `c'` in `z'`'s component of `H`, hence `¬H.Reachable x' c'`
  obtain ⟨c', hvc', hrcz⟩ := exists_adj_reachable_in_del z'.2 (hG.preconnected v z'.1)
  have hnc_x : ¬H.Reachable x' c' := fun hxc => hnz' (hxc.trans hrcz)
  -- Step 5: `[b'.1, a'.1, v, c'.1]` is an induced `P₄` in `G`!
  have hna_c : ¬G.Adj a'.1 c'.1 := fun hadj =>
    hnc_x (hra_x.trans (SimpleGraph.Adj.reachable (G := H) hadj))
  have hnb_c : ¬G.Adj b'.1 c'.1 := fun hadj =>
    hnc_x (hrb_x.trans (SimpleGraph.Adj.reachable (G := H) hadj))
  have hba_ne_c : b'.1 ≠ c'.1 := fun h => hnc_x (Subtype.ext h ▸ hrb_x)
  have ha_ne_c : a'.1 ≠ c'.1 := fun h => hnc_x (Subtype.ext h ▸ hra_x)
  refine ⟨b'.1, a'.1, v, c'.1, isInducedPath_four G hab'.symm hva'.symm hvc'
    (fun h => hnvb' h.symm) hnb_c hna_c b'.2 hba_ne_c ha_ne_c⟩

/-- **Seinsche's Theorem (1974):** Every finite nontrivial graph `G` such that both `G` and `Gᶜ`
are connected contains an induced `P₄`. -/
theorem exists_induced_P4_of_connected_compl :
    ∀ n : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] [Nontrivial β]
      (G : SimpleGraph β), Fintype.card β = n → G.Connected → Gᶜ.Connected →
      ∃ a b c d : β, isInducedPath G [a, b, c, d] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β _ _ _ G hcard hG hGc
    classical
    -- If `n ≤ 2`, impossible because a connected 2-vertex graph is `⊤`, whose complement `⊥` is disconnected
    have hn3 : 3 ≤ n := by
      have h2 : 2 ≤ Fintype.card β := Fintype.one_lt_card
      by_contra hlt
      have hcard2 : Fintype.card β = 2 := by omega
      obtain ⟨u, v, huv⟩ := exists_pair_ne β
      have htop : ∀ x y : β, x ≠ y → G.Adj x y := by
        intro x y hxy
        have hpair : ∀ z : β, z = u ∨ z = v := by
          intro z
          have hsub : ({u, v} : Finset β) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, hcard2])
          have : z ∈ ({u, v} : Finset β) := by rw [hsub]; exact Finset.mem_univ z
          simpa using this
        obtain ⟨p⟩ := hG.preconnected u v
        have huv_adj : G.Adj u v := by
          cases p with
          | nil => exact (huv rfl).elim
          | @cons _ w _ huw _ =>
            rcases hpair w with rfl | rfl
            · exact (huw.ne rfl).elim
            · exact huw
        rcases hpair x with rfl | rfl <;> rcases hpair y with rfl | rfl
        · exact (hxy rfl).elim
        · exact huv_adj
        · exact huv_adj.symm
        · exact (hxy rfl).elim
      obtain ⟨q⟩ := hGc.preconnected u v
      cases q with
      | nil => exact huv rfl
      | @cons _ w _ hcw _ => exact hcw.2 (htop u w hcw.1)
    obtain ⟨v⟩ := hG.nonempty
    let γ := {w : β // w ≠ v}
    have hcard_γ : Fintype.card γ = n - 1 := by
      have h1 : Fintype.card {w : β // w = v} = 1 := Fintype.card_unique
      have h2 := Fintype.card_subtype_compl (fun w : β => w = v)
      have heq : Fintype.card γ = Fintype.card {w : β // ¬w = v} := rfl
      omega
    have : Nontrivial γ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let H : SimpleGraph γ := G.induce {w : β | w ≠ v}
    by_cases hH : H.Connected
    · by_cases hHc : Hᶜ.Connected
      · -- Both `H` and `Hᶜ` are connected on `n - 1 < n` vertices: apply IH!
        obtain ⟨a, b, c, d, hp4⟩ := ih (n - 1) (by omega) H hcard_γ hH hHc
        refine ⟨a.1, b.1, c.1, d.1, ?_⟩
        obtain ⟨hnodup, hadj_iff⟩ := hp4
        refine ⟨?_, ?_⟩
        · have hinj : Function.Injective (Subtype.val : γ → β) := Subtype.val_injective
          simpa using hnodup.map hinj
        · intro i j
          have := hadj_iff ⟨i.1, by simp⟩ ⟨j.1, by simp⟩
          fin_cases i <;> fin_cases j <;> simp [H] at this ⊢ <;> exact this
      · -- `Gᶜ - v` is disconnected (`Hᶜ = Gᶜ.induce {w | w ≠ v}`): apply core step to `Gᶜ`!
        have hHc_eq : Hᶜ = Gᶜ.induce {w : β | w ≠ v} := by
          ext x y
          simp only [H, SimpleGraph.compl_adj, SimpleGraph.induce_adj]
          constructor
          · rintro ⟨hne, hnadj⟩; exact ⟨fun h => hne (Subtype.ext h), hnadj⟩
          · rintro ⟨hne, hnadj⟩; exact ⟨fun h => hne (congrArg Subtype.val h), hnadj⟩
        rw [hHc_eq] at hHc
        have hGcc : (Gᶜ)ᶜ.Connected := by rwa [compl_compl]
        obtain ⟨a, b, c, d, hp4⟩ := exists_induced_P4_of_del_disconnected Gᶜ hGc hGcc hHc
        obtain ⟨hnodup, hadj_iff⟩ := hp4
        have h01 : Gᶜ.Adj a b := (hadj_iff ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (by simp)
        have h12 : Gᶜ.Adj b c := (hadj_iff ⟨1, by simp⟩ ⟨2, by simp⟩).mpr (by simp)
        have h23 : Gᶜ.Adj c d := (hadj_iff ⟨2, by simp⟩ ⟨3, by simp⟩).mpr (by simp)
        have h02 : ¬Gᶜ.Adj a c := fun h => by
          have := (hadj_iff ⟨0, by simp⟩ ⟨2, by simp⟩).mp h; simp at this
        have h03 : ¬Gᶜ.Adj a d := fun h => by
          have := (hadj_iff ⟨0, by simp⟩ ⟨3, by simp⟩).mp h; simp at this
        have h13 : ¬Gᶜ.Adj b d := fun h => by
          have := (hadj_iff ⟨1, by simp⟩ ⟨3, by simp⟩).mp h; simp at this
        have hne_ac : a ≠ c := by simp at hnodup; exact hnodup.1.2.1
        have hne_ad : a ≠ d := by simp at hnodup; exact hnodup.1.2.2
        have hne_bd : b ≠ d := by simp at hnodup; exact hnodup.2.1.2
        have hG_bd : G.Adj b d := by by_contra h; exact h13 ⟨hne_bd, h⟩
        have hG_da : G.Adj d a := by by_contra h; exact h03 ⟨hne_ad, fun h' => h h'.symm⟩
        have hG_ac : G.Adj a c := by by_contra h; exact h02 ⟨hne_ac, h⟩
        -- `[b, d, a, c]` is an induced `P₄` in `G`!
        exact ⟨b, d, a, c, isInducedPath_four G hG_bd hG_da hG_ac
          (fun h => h01.2 h.symm) (fun h => h12.2 h) (fun h => h23.2 h.symm)
          h01.1.symm h12.1 h23.1.symm⟩
    · exact exists_induced_P4_of_del_disconnected G hG hGc hH

/-- Full proof of Written on the Wall II, Conjecture 137. -/
theorem conjecture137_proof [Nontrivial α] (G : SimpleGraph α) (h : G.Connected) :
    (4 : ℝ) / WOWII137.pathCoverNumber Gᶜ ≤ WOWII137.path G := by
  classical
  -- Step 1: `2 ≤ path G` (since `G` is connected and nontrivial, it has an edge)
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨p⟩ := h.preconnected u v
  have hex_edge : ∃ a b : α, G.Adj a b := by
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ huw _ => exact ⟨u, w, huw⟩
  obtain ⟨a, b, hab⟩ := hex_edge
  have hpath2 : 2 ≤ WOWII137.path G := by
    have hp2 : isInducedPath G [a, b] := by
      refine ⟨by simp [hab.ne], ?_⟩
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]
    exact length_le_path_of_isInducedPath G [a, b] hp2
  -- Step 2: `1 ≤ pathCoverNumber Gᶜ`
  let S : Set ℕ := { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover Gᶜ P }
  have hSne : S.Nonempty := by
    let P₀ : Finset (Finset α) := Finset.univ.image fun x => {x}
    refine ⟨P₀.card, P₀, rfl, ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      obtain ⟨x1, _, rfl⟩ := Finset.mem_image.mp hs1
      obtain ⟨x2, _, rfl⟩ := Finset.mem_image.mp hs2
      have hxne : x1 ≠ x2 := fun h => hne (by rw [h])
      simp [hxne]
    · intro x _
      exact Finset.mem_biUnion.mpr ⟨{x}, Finset.mem_image_of_mem _ (Finset.mem_univ x),
        Finset.mem_singleton_self x⟩
    · intro s hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨x, x, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  have hmem_pc : WOWII137.pathCoverNumber Gᶜ ∈ S := Nat.sInf_mem hSne
  obtain ⟨P, hPcard, hPcov⟩ := hmem_pc
  have hpc_pos : 1 ≤ WOWII137.pathCoverNumber Gᶜ := by
    by_contra h0
    have hcard0 : P.card = 0 := by omega
    have hPe : P = ∅ := Finset.card_eq_zero.mp hcard0
    have hu_in := hPcov.2.1 (Finset.mem_univ u)
    simp [hPe] at hu_in
  -- Step 3: Split on `pathCoverNumber Gᶜ ≥ 2` vs `= 1`
  by_cases hpc2 : 2 ≤ WOWII137.pathCoverNumber Gᶜ
  · have hpc_pos_r : (0 : ℝ) < (WOWII137.pathCoverNumber Gᶜ : ℝ) := by exact_mod_cast (by omega : 0 < _)
    have hpc2_r : (2 : ℝ) ≤ (WOWII137.pathCoverNumber Gᶜ : ℝ) := by exact_mod_cast hpc2
    have hpath2_r : (2 : ℝ) ≤ (WOWII137.path G : ℝ) := by exact_mod_cast hpath2
    rw [div_le_iff₀ hpc_pos_r]
    nlinarith
  · have hpc1 : WOWII137.pathCoverNumber Gᶜ = 1 := by omega
    rw [hpc1, Nat.cast_one, div_one]
    -- `P.card = 1` implies `Gᶜ` is covered by a single path, hence `Gᶜ` is connected!
    have hP1 : P.card = 1 := by omega
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hP1
    obtain ⟨x₀, y₀, q, _, hs_eq⟩ := hPcov.2.2 s (Finset.mem_singleton_self s)
    have hGc : Gᶜ.Connected := by
      refine ⟨fun w₁ w₂ => ?_⟩
      have hreach_x0 : ∀ w : α, Gᶜ.Reachable x₀ w := by
        intro w
        have hw_bi := hPcov.2.1 (Finset.mem_univ w)
        have hw_s : w ∈ s := by simpa using hw_bi
        rw [hs_eq, List.mem_toFinset] at hw_s
        exact (q.takeUntil w hw_s).reachable
      exact (hreach_x0 w₁).symm.trans (hreach_x0 w₂)
    obtain ⟨a, b, c, d, hp4⟩ := exists_induced_P4_of_connected_compl (Fintype.card α) G rfl h hGc
    have h4 : 4 ≤ WOWII137.path G := length_le_path_of_isInducedPath G [a, b, c, d] hp4
    exact_mod_cast h4

end WOWII137
