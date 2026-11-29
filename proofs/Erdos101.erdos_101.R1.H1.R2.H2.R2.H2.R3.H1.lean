import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R3
-- Credit: @ThomasRbr
-- Idea: the four parts are pairwise disjoint subsets of S, so their sizes add up to the size of their union,
-- which is at most |S|. Each part has at least η|S| points, so 4η|S| ≤ |S|, and |S| ≥ 1 gives 4η ≤ 1.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3.H1 := by
  intro η _hη S W0 W1 W2 W3 hS h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3
  have hU : (W0 ∪ W1 ∪ W2 ∪ W3).card = W0.card + W1.card + W2.card + W3.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact d01
    · exact Finset.disjoint_union_left.2 ⟨d02, d12⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨d03, d13⟩, d23⟩
  have hsub : W0 ∪ W1 ∪ W2 ∪ W3 ⊆ S :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3
  have hle : W0.card + W1.card + W2.card + W3.card ≤ S.card := hU ▸ Finset.card_le_card hsub
  refine ⟨hle, ?_⟩
  have hleR : ((W0.card : ℝ) + W1.card + W2.card + W3.card) ≤ S.card := by exact_mod_cast hle
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS
  have h4 : (4 * η) * S.card ≤ 1 * S.card := by linarith
  exact le_of_mul_le_mul_right h4 hpos
