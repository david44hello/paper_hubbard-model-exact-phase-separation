-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.KernelPrice
public import WeakExchange.FlexMatchPair
public import FixedU.CWave
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

lemma pauli_split (E : Region d L) (χ : Sites d L → Spinor)
    (hχ : ∀ x, ∑ i, ‖χ x i‖^2 = 1) (F : ι → Finset (Sites d L) → ℂ) :
    Weighted (pauliPair (stdSign _) E χ hχ F)
      (fun i => pauliPair (stdSign _) E χ hχ (fun _ : Fin 1 => F i))
      (holeWeight F) (fun i => holeWeight (fun _ : Fin 1 => F i)) := by
  refine ⟨by simp only [holeWeight,Fin.sum_univ_one],fun _ => rfl,fun _ => rfl,?_⟩
  simp only [holeWeight_smul_pauliPair_Γ]
  ext a b
  simp only [Matrix.sum_apply,unnormHoleGamma,Matrix.of_apply,Fin.sum_univ_one]
  split <;> simp [Finset.sum_mul]

variable [Mesh]

def labelList (l : ℕ) (v : Sites d L) (f : ι → CWave d L) (ω : Sites d L → Label (Sites d L)) :=
  fun i => labelAmp d L l v (f i) ω

def mixWeight (l : ℕ) (v : Sites d L) (f : ι → CWave d L) (ω : Sites d L → Label (Sites d L)) :=
  holeWeight (labelList l v f ω)

def mixPair (l : ℕ) (v : Sites d L) (f : ι → CWave d L) (ω : Sites d L → Label (Sites d L)) :=
  pauliPair (stdSign _) Finset.univ (labelSpinor d L l v ω) (labelSpinor_unit d L l v ω)
    (labelList l v f ω)

lemma mix_weight (l : ℕ) (v : Sites d L) (f : ι → CWave d L) (ω : Sites d L → Label (Sites d L)) :
    mixWeight l v f ω = ∑ i, spinLabelWeight d L l v (f i) ω := rfl

theorem mix_split (l : ℕ) (v : Sites d L) (f : ι → CWave d L) (ω : Sites d L → Label (Sites d L)) :
    Weighted (mixPair l v f ω) (fun i => rawPair d L l v (f i) ω)
      (mixWeight l v f ω) (fun i => spinLabelWeight d L l v (f i) ω) := by
  refine ⟨mix_weight _ _ _ _,fun i => rfl,fun i => rfl,?_⟩
  refine (pauli_split Finset.univ _ (labelSpinor_unit d L l v ω) (labelList l v f ω)).kernel.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  let F : Fin 1 → Finset (Sites d L) → ℂ := fun _ => labelList l v f ω i
  have hh : labelAmp d L l v (f i) ω = F 0 := rfl
  rw [spinLabelWeight_eq_holeWeight v (f i) ω F hh,rawPair_Γ,
    rawDensityMatrix_eq_normHoleGamma v (f i) ω F hh,pauliPair_Γ]

def mixCut (l : ℕ) (v : Sites d L) (Ω : Region d L) (f : ι → CWave d L)
    (ω : Sites d L → Label (Sites d L)) :=
  (mixPair l v f ω).truncate (regionInd Ω) (regionInd_mem_Icc Ω)

theorem mix_cut_split (l : ℕ) (v : Sites d L) (Ω : Region d L) (f : ι → CWave d L)
    (ω : Sites d L → Label (Sites d L)) :
    Weighted (mixCut l v Ω f ω) (fun i => truncPair d L l v Ω (f i) ω)
      (mixWeight l v f ω) (fun i => spinLabelWeight d L l v (f i) ω) :=
  (mix_split l v f ω).truncate _ _

end ExactHubbard.Coherent
