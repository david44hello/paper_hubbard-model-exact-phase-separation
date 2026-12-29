-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Relabel
public import FixedU.Marginals
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L]

abbrev shiftO (t : V d L) := Equiv.prodCongr (Equiv.addLeft t) (Equiv.refl (Fin 2))
abbrev shiftS (t : V d L) := (Equiv.addLeft t).finsetCongr
abbrev shiftSigns (t : V d L) := Signs (shiftO (d := d) t)

variable {t : V d L} {g : Occupation d L → ℝ}

omit [NeZero L] in
lemma add_left_app (t x : V d L) : (Equiv.addLeft t) x = t+x := rfl

lemma valid_pull (t : V d L) (g : Occupation d L → ℝ) {ψ : Vec d L} (hp : ψ ∈ sectorP d L 0) :
    pull (shiftO (d := d) t) g ψ ∈ sectorP d L 0 := by
  constructor
  · intro X hX
    have hn : ¬NoDouble (X.map (shiftO (d := d) t).toEmbedding) := by
      intro hd
      apply hX
      intro x h
      exact hd (t+x) ⟨Finset.mem_map_of_mem _ h.1, Finset.mem_map_of_mem _ h.2⟩
    rw [pull_apply,hp.1 _ hn,mul_zero]
  · intro X hX
    rw [pull_apply,hp.2 _ (by rw [Finset.card_map]; exact hX),mul_zero]

theorem translate_singlet (hg : shiftSigns (d := d) t g) (x y : V d L) :
    Transports (shiftO (d := d) t) g (singletOp x y) (singletOp (t+x) (t+y)) := by
  have c (z : V d L) : Transports (shiftO (d := d) t) g (singleOp z) (singleOp (t+z)) := by
    have hn : Transports (shiftO (d := d) t) g (siteNumber z) (siteNumber (t+z)) := by
      unfold siteNumber
      apply Transports.sumOn
      intro i
      exact transport_bilinear hg (z,i) (z,i)
    rw [singleOp,singleOp,show (2 : Op d L) = 1 + 1 from one_add_one_eq_two.symm]
    exact hn.mul (((Transports.one _ _).add (Transports.one _ _)).sub hn)
  have spin (z : V d L) (a : Fin 3) : Transports (shiftO (d := d) t) g
      (spinOp a z) (spinOp a (t+z)) := by
    unfold spinOp
    apply Transports.sumOn
    intro i
    apply Transports.sumOn
    intro j
    exact (transport_bilinear hg (z,i) (z,j)).smul _
  unfold singletOp
  refine (((c x).mul (c y)).smul _).sub ?_
  apply Transports.sumOn
  exact fun a => (spin x a).mul (spin y a)

lemma place_translation (t x : V d L) (a : Offset d) :
    t + place (d := d) x a = place (d := d) (t+x) a := by
  ext j
  simp [place,add_assoc]

lemma translate_word (hg : shiftSigns (d := d) t g) (x : V d L) {S : Finset (Offset d)}
    (p : PolynomialOn d S) :
    Transports (shiftO (d := d) t) g (realize (d := d) x p) (realize (d := d) (t+x) p) := by
  unfold realize
  dsimp only
  apply Transports.sum
  intro term
  apply Transports.smul
  apply Transports.prod
  intro ij
  have h := transport_bilinear hg (place (d := d) x ij.1.1.val,ij.1.2)
      (place (d := d) x ij.2.1.val,ij.2.2)
  simpa only [shiftO,Equiv.prodCongr_apply,Prod.map_apply,add_left_app (d := d),Equiv.refl_apply,place_translation] using h

lemma translated_support (t x : V d L) (sh : Shape d) :
    shiftS (d := d) t (sh.sites.image (place (d := d) x)) =
      sh.sites.image (place (d := d) (t+x)) := by
  ext y
  change y ∈ (sh.sites.image (place (d := d) x)).map (Equiv.addLeft t).toEmbedding ↔ _
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨a,ha,(place_translation t x a).symm⟩
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_map.mpr ⟨_,Finset.mem_image_of_mem _ ha,place_translation t x a⟩

theorem translate_term (hg : shiftSigns (d := d) t g) (p : Recipe d) (S : SetOfSites d L) :
    Transports (shiftO (d := d) t) g (localTerm p S) (localTerm p (shiftS (d := d) t S)) := by
  unfold localTerm
  apply Transports.sum
  intro sh
  let f (x : V d L) := if sh.sites.image (place (d := d) x) = shiftS (d := d) t S
    then realize (d := d) x sh.words else 0
  have eq := Equiv.sum_comp (Equiv.addLeft t) f
  unfold f at eq
  rw [← eq]
  apply Transports.sumOn
  intro x
  simp only [add_left_app (d := d),← translated_support (d := d) t x sh,Equiv.apply_eq_iff_eq]
  split
  · exact translate_word hg x _
  · exact Transports.zero _ _

theorem translate_bond (hg : shiftSigns (d := d) t g) (J : ℝ) (ψ : Vec d L) (x y : V d L) :
    bond J (pull (shiftO (d := d) t) g ψ) x y = bond J ψ (t+x) (t+y) := by
  have h : (torusGraph d.toNat L).Adj (t+x) (t+y) ↔ (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph,add_assoc]
  simp only [bond,h,(translate_singlet hg x y).eval hg ψ]

theorem translate_terms (hg : shiftSigns (d := d) t g) (Z : Perturbation d) (J : ℝ)
    {ψ : Vec d L} (hp : ψ ∈ sectorP d L 0) (S : SetOfSites d L) :
    terms Z J (pull (shiftO (d := d) t) g ψ) S = terms Z J ψ (shiftS (d := d) t S) := by
  have he (p : Recipe d) :
      expect (compress (d := d) (localTerm p S)) (pull (shiftO (d := d) t) g ψ) =
      expect (compress (d := d) (localTerm p (shiftS (d := d) t S))) ψ := by
    rw [proj_expect _ (valid_pull t g hp).1,proj_expect _ hp.1]
    exact (translate_term hg p S).eval hg ψ
  unfold terms
  congr 1
  · simp only [Perturbation.term,expect_add (d := d),Perturbation.first,Perturbation.rest,he]
  have hpairs (x y : V d L) : shiftS (d := d) t {x,y} = {t+x,t+y} := by
    change Finset.map _ _ = _
    simp
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t) _)
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t) _)
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [add_left_app (d := d),← hpairs,Equiv.apply_eq_iff_eq,translate_bond hg]
end Spin

end FixedU
