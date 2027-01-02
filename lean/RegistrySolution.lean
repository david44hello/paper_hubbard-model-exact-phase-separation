-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubicResults
public import ExactHubbard.PlanarFixed
public import ExactHubbard.LowProof
public import ExactHubbard.ContourProof
public import ExactHubbard.TreeProof
public import ExactHubbard.PriceProof
public import ExactHubbard.Few
import Mathlib

/-! # Main results on the two lattices

The intermediate grid statements use the prescribed product cutoffs.
Dense-region joins use the upper contact. The low-region argument uses the lower contact.
-/

@[expose] public section
noncomputable section
namespace ExactHubbard
open HubbardCoexistence

theorem fixed_radius_both (d : Dim) : Leaf.FixedRadius d := by
  cases d
  · exact Layout.planar_fixed
  · exact Layout.cubic_fixed

theorem cutoff_8_1_proved : cutoff_8_1 :=
  fun d => Leaf.cutoff_of_mixed (Leaf.mixed_of_dense (Leaf.dense_of_fixed (fixed_radius_both d)))

theorem cutoff_9_1_proved : cutoff_9_1 := paper_9_1 cutoff_5_3_proved cutoff_8_1_proved

theorem proposition_9_2_proved : proposition_9_2 := paper_9_2 cutoff_9_1_proved

theorem theorem_1_1_proved : theorem_1_1 := main_of_affinity proposition_9_2_proved

theorem corollary_1_2_proved : corollary_1_2 := corollary_of_main theorem_1_1_proved

theorem theorem_1_3_proved : theorem_1_3 := spatial_of_leaf cutoff_8_1_proved

theorem theorem_1_4_proved : theorem_1_4 := stability_of_affinity proposition_9_2_proved

end ExactHubbard
