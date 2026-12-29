-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Large31MeanLabel
import WeakExchange.TextureSpin
import WeakExchange.TextureMatrix
import WeakExchange.SpinWallsBase
import WeakExchange.CellBudgetCells
import WeakExchange.AngleMeanSmallScale
import Mathlib

/-!
# Bad walls: one position of the hole (`SquareTJ.Large31MeanSite`)

`bad_site` bounds the weight of the labels for which `x` is a bad place, for fixed background holes `Y`, if no other
hole is within `5 l` of `x`: by the singlets in the box of radius `5 l` and by `n / (κ² l²)`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The box of radius `r` around `x`. -/
def boxAt (r : ℕ) (x : Sites .d2 L) : Region .d2 L := Finset.univ.filter fun z => torusMaxDist x z ≤ r

lemma mem_boxAt {r : ℕ} {x z : Sites .d2 L} : z ∈ boxAt r x ↔ torusMaxDist x z ≤ r := by
  simp [boxAt]

lemma card_boxAt_le (r : ℕ) (x : Sites .d2 L) : (boxAt r x).card ≤ (2 * r + 1) ^ 2 :=
  WeakExchange.AngleMean.card_ball_le_intCube (d := .d2) Finset.univ x r

/-- The cells that meet the box of radius `2 l + 1`. -/
def nearCells (l : ℕ) (cell : Sites .d2 L → ι) (x : Sites .d2 L) : Finset ι :=
  (boxAt (2 * l + 1) x).image cell

lemma near_dist {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) {x z : Sites .d2 L} {I : ι}
    (hI : I ∈ nearCells l cell x) (hz : cell z = I) : torusMaxDist x z ≤ 5 * l := by
  obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp hI
  have h1 := mem_boxAt.mp hu
  have h2 := hc.diam u z (hz.trans hu'.symm)
  have h3 := torusMaxDist_triangle x u z
  omega

lemma card_nearCells_le {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) (x : Sites .d2 L) :
    (nearCells l cell x).card ≤ 121 := by
  classical
  have h1 : (nearCells l cell x).card * l ^ 2 ≤ (boxAt (5 * l) x).card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    calc ∑ _I ∈ nearCells l cell x, l ^ 2
        ≤ ∑ I ∈ nearCells l cell x, (Finset.univ.filter fun z => cell z = I).card := by
          refine Finset.sum_le_sum fun I hI => ?_
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hI
          have := hc.card_ge u
          convert this
      _ = ((nearCells l cell x).biUnion fun I => Finset.univ.filter fun z => cell z = I).card := by
          refine (Finset.card_biUnion fun I _ I' _ hne => ?_).symm
          refine Finset.disjoint_left.mpr fun z h h' => hne ?_
          exact (Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp h').2
      _ ≤ _ := by
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨I, hI, hz'⟩ := Finset.mem_biUnion.mp hz
          exact mem_boxAt.mpr (near_dist hl hc hI (Finset.mem_filter.mp hz').2)
  have h2 := h1.trans (card_boxAt_le (5 * l) x)
  have h3 : (2 * (5 * l) + 1) ^ 2 ≤ 121 * l ^ 2 := by nlinarith
  have h4 : 0 < l ^ 2 := by positivity
  exact Nat.le_of_mul_le_mul_right (h2.trans h3) h4

/-- A cell near `x` has at least `l² - 1` spins if `x` is the only hole within `5 l`. -/
lemma card_cellSites_ge {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) {x : Sites .d2 L}
    {Y : Finset (Sites .d2 L)} (hY : ∀ z ∈ Y, ¬torusMaxDist x z ≤ 5 * l) {I : ι} (hI : I ∈ nearCells l cell x) :
    l ^ 2 - 1 ≤ (cellSites cell (insert x Y) I).card := by
  classical
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hI
  have h1 : l ^ 2 ≤ (Finset.univ.filter fun z => cell z = cell u).card := by
    have := hc.card_ge u
    convert this
  have h2 : ((Finset.univ.filter fun z => cell z = cell u).erase x) ⊆ cellSites cell (insert x Y) (cell u) := by
    intro z hz
    obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz', fun h => ?_⟩
    rcases Finset.mem_insert.mp h with h | h
    · exact hzx h
    · exact hY z h (near_dist hl hc hI hz')
  have h3 := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun z => cell z = cell u) (a := x)
  have h4 := Finset.card_le_card h2
  omega

lemma cellSites_subset {l : ℕ} (hl : 1 ≤ l) {cell : Sites .d2 L → ι} (hc : CellShape l cell) {x : Sites .d2 L}
    {X : Finset (Sites .d2 L)} {I : ι} (hI : I ∈ nearCells l cell x) :
    cellSites cell X I ⊆ boxAt (5 * l) x \ X := by
  intro z hz
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_sdiff.mpr ⟨mem_boxAt.mpr (near_dist hl hc hI h1), h2⟩

/-- A bad place has a cell with many flipped sites or two cells with different directions. -/
lemma bad_cases {l : ℕ} (hl : 1 ≤ l) {t κ : ℝ} (hκ : 0 < κ) {cell : Sites .d2 L → ι} (hc : CellShape l cell)
    {x : Sites .d2 L} {Y : Finset (Sites .d2 L)} (hY : ∀ z ∈ Y, ¬torusMaxDist x z ≤ 5 * l)
    {ω : ι → Label (Sites .d2 L)} (hbad : BadAt l t κ cell Y ω x) :
    (∃ I ∈ nearCells l cell x, t < ((ω I).2.card : ℝ)) ∨
      ∃ I ∈ nearCells l cell x, ∃ I' ∈ nearCells l cell x,
        4 * κ ^ 2 ≤ ‖blochDir (dirVec (ω I).1) - blochDir (dirVec (ω I').1)‖ ^ 2 := by
  obtain ⟨z, z', h1, h2, h3⟩ := hbad
  have hz : cell z ∈ nearCells l cell x := Finset.mem_image_of_mem _ (mem_boxAt.mpr (by omega))
  have hz' : cell z' ∈ nearCells l cell x :=
    Finset.mem_image_of_mem _ (mem_boxAt.mpr ((torusMaxDist_triangle x z z').trans (by omega)))
  by_contra hcon
  push Not at hcon
  obtain ⟨hf, hd⟩ := hcon
  refine h3 ⟨fun u hu => ⟨fun h => hY u hu (near_dist hl hc hz h), fun h => hY u hu (near_dist hl hc hz' h)⟩,
    hf _ hz, hf _ hz', ?_⟩
  have hunit : ∀ I, ∑ i : Fin 2, ‖dirVec (ω I).1 i‖ ^ 2 = 1 := fun I => WeakExchange.Wall.dirVec_norm_sq_sum (ω I).1
  have h4 := hd _ hz _ hz'
  rw [norm_blochDir_sub_sq_eq_four_mul_angle (hunit _) (hunit _)] at h4
  linarith

/-- The constant of `bad_site`. -/
def siteConst : ℝ := 600000

/-- The weight of the bad labels for one position of the hole. -/
theorem bad_site {l : ℕ} (hl : 2 ≤ l) {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) {cell : Sites .d2 L → ι}
    (hc : CellShape l cell) {x : Sites .d2 L} {Y : Finset (Sites .d2 L)} (hY : ∀ z ∈ Y, ¬torusMaxDist x z ≤ 5 * l)
    (Ψ : Cfg (Sites .d2 L) → ℂ) (hΨ : Dummy (insert x Y) Ψ) :
    (∫ ω, (open Classical in if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω Ψ‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) ι) ≤
      siteConst * ((1 / (t * (l : ℝ) ^ 2) + 1 / (κ ^ 2 * (l : ℝ) ^ 4)) *
        HubbardDoping.Spin.pairSum (boxAt (5 * l) x \ insert x Y) Ψ + sqn Ψ / (κ ^ 2 * (l : ℝ) ^ 2)) := by
  classical
  set X := insert x Y with hX
  set S := nearCells l cell x with hS
  set B := boxAt (5 * l) x \ X with hB
  set A := HubbardDoping.Spin.pairSum B Ψ with hA
  have hl1 : 1 ≤ l := by omega
  have hl0 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hm1 : 1 ≤ l ^ 2 - 1 := by have : 4 ≤ l ^ 2 := by nlinarith
                                 omega
  have hmR : ((l ^ 2 - 1 : ℕ) : ℝ) = (l : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hml : 3 / 4 * (l : ℝ) ^ 2 ≤ ((l ^ 2 - 1 : ℕ) : ℝ) := by rw [hmR]; nlinarith
  have hm0 : (0 : ℝ) < ((l ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hN0 : 0 ≤ sqn Ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let F1 : ι → (ι → Label (Sites .d2 L)) → ℝ := fun I ω =>
    if t < ((ω I).2.card : ℝ) then ‖ampl cell X ω Ψ‖ ^ 2 else 0
  let F2 : ι → ι → (ι → Label (Sites .d2 L)) → ℝ := fun I I' ω =>
    ‖blochDir (dirVec (ω I).1) - blochDir (dirVec (ω I').1)‖ ^ 2 * ‖ampl cell X ω Ψ‖ ^ 2
  have hF1 : ∀ I ∈ S, Integrable (F1 I) (allMeasure (Sites .d2 L) ι) ∧
      ∫ ω, F1 I ω ∂allMeasure (Sites .d2 L) ι ≤ 8 / 3 / (t * (l : ℝ) ^ 2) * A := by
    intro I hI
    obtain ⟨h1, h2⟩ := flip_weight cell X Ψ hΨ I ht hm0
      (by exact_mod_cast card_cellSites_ge hl1 hc hY hI)
    refine ⟨h1, h2.trans ?_⟩
    refine mul_le_mul ?_ (pairSum_mono (cellSites_subset hl1 hc hI) Ψ)
      (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
        Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hml ht.le
    linarith
  have hF2 : ∀ I ∈ S, ∀ I' ∈ S, Integrable (F2 I I') (allMeasure (Sites .d2 L) ι) ∧
      ∫ ω, F2 I I' ω ∂allMeasure (Sites .d2 L) ι ≤
        64 / 3 / (l : ℝ) ^ 2 * sqn Ψ + 1280 / 9 / (l : ℝ) ^ 4 * A := by
    intro I hI I' hI'
    obtain ⟨h1, h2⟩ := ampl_blochDir_sub_sq_integral_le cell X Ψ hΨ I I' hm1
    refine ⟨h1, h2.trans ?_⟩
    have hr0 : 0 ≤ 64 / 3 / (l : ℝ) ^ 2 * sqn Ψ + 1280 / 9 / (l : ℝ) ^ 4 * A := by positivity
    split_ifs with h3 h4
    · exact hr0
    · exact absurd h4 (by
        have h5 := card_cellSites_ge hl1 hc hY hI
        have h6 := card_cellSites_ge hl1 hc hY hI'
        rw [← hX] at h5 h6
        rintro (h | h) <;> omega)
    · rw [add_zero]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ hN0) (mul_le_mul ?_
        (pairSum_mono (Finset.union_subset (cellSites_subset hl1 hc hI) (cellSites_subset hl1 hc hI')) Ψ)
        (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
          Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      · rw [div_le_div_iff₀ hm0 (by positivity)]; linarith
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := pow_le_pow_left₀ (by positivity) hml 2
        nlinarith
  let G : (ι → Label (Sites .d2 L)) → ℝ := fun ω =>
    ∑ I ∈ S, F1 I ω + ∑ I ∈ S, ∑ I' ∈ S, 1 / (4 * κ ^ 2) * F2 I I' ω
  have hGint : Integrable G (allMeasure (Sites .d2 L) ι) :=
    (integrable_finsetSum _ fun I hI => (hF1 I hI).1).add
      (integrable_finsetSum _ fun I hI => integrable_finsetSum _ fun I' hI' => ((hF2 I hI I' hI').1).const_mul _)
  have hF10 : ∀ I ω, 0 ≤ F1 I ω := fun I ω => by dsimp only [F1]; split_ifs <;> positivity
  have hF20 : ∀ I I' ω, 0 ≤ 1 / (4 * κ ^ 2) * F2 I I' ω := fun I I' ω => by dsimp only [F2]; positivity
  have hle : ∀ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell X ω Ψ‖ ^ 2 else 0) ≤ G ω := by
    intro ω
    have hs1 : 0 ≤ ∑ I ∈ S, F1 I ω := Finset.sum_nonneg fun I _ => hF10 I ω
    have hs2 : 0 ≤ ∑ I ∈ S, ∑ I' ∈ S, 1 / (4 * κ ^ 2) * F2 I I' ω :=
      Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun I' _ => hF20 I I' ω
    split_ifs with hbad
    · rcases bad_cases hl1 hκ hc hY hbad with ⟨I, hI, hf⟩ | ⟨I, hI, I', hI', hd⟩
      · have h1 : F1 I ω = ‖ampl cell X ω Ψ‖ ^ 2 := ite_eq_left hf
        have h2 := Finset.single_le_sum (f := fun I => F1 I ω) (fun I _ => hF10 I ω) hI
        dsimp only [G]
        linarith
      · have h1 : ‖ampl cell X ω Ψ‖ ^ 2 ≤ 1 / (4 * κ ^ 2) * F2 I I' ω := by
          dsimp only [F2]
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hd (sq_nonneg ‖ampl cell X ω Ψ‖)
          linarith
        have h2 := Finset.single_le_sum (f := fun I' => 1 / (4 * κ ^ 2) * F2 I I' ω)
          (fun I' _ => hF20 I I' ω) hI'
        have h3 := Finset.single_le_sum (f := fun I => ∑ I' ∈ S, 1 / (4 * κ ^ 2) * F2 I I' ω)
          (fun I _ => Finset.sum_nonneg fun I' _ => hF20 I I' ω) hI
        dsimp only [G]
        linarith
    · dsimp only [G]; linarith
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by
    split_ifs <;> positivity) hGint (Filter.Eventually.of_forall hle)).trans ?_
  have hcard : (S.card : ℝ) ≤ 121 := by exact_mod_cast card_nearCells_le hl1 hc x
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  set u := 8 / 3 / (t * (l : ℝ) ^ 2) * A with hu
  set v := 64 / 3 / (l : ℝ) ^ 2 * sqn Ψ + 1280 / 9 / (l : ℝ) ^ 4 * A with hv
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hI1 : ∫ ω, G ω ∂allMeasure (Sites .d2 L) ι ≤ S.card * u + S.card * (S.card * (1 / (4 * κ ^ 2) * v)) := by
    dsimp only [G]
    rw [integral_add (integrable_finsetSum _ fun I hI => (hF1 I hI).1)
      (integrable_finsetSum _ fun I hI => integrable_finsetSum _ fun I' hI' => ((hF2 I hI I' hI').1).const_mul _),
      integral_finsetSum _ fun I hI => (hF1 I hI).1,
      integral_finsetSum _ fun I hI => integrable_finsetSum _ fun I' hI' => ((hF2 I hI I' hI').1).const_mul _]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun I hI => (hF1 I hI).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    · refine (Finset.sum_le_sum fun I hI => ?_).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      rw [integral_finsetSum _ fun I' hI' => ((hF2 I hI I' hI').1).const_mul _]
      refine (Finset.sum_le_sum fun I' hI' => ?_).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hF2 I hI I' hI').2 (by positivity)
  have hw0 : 0 ≤ 1 / (4 * κ ^ 2) * v := by positivity
  have h1 : (S.card : ℝ) * u ≤ 121 * u := mul_le_mul_of_nonneg_right hcard hu0
  have h2 : (S.card : ℝ) * (S.card * (1 / (4 * κ ^ 2) * v)) ≤ 121 * (121 * (1 / (4 * κ ^ 2) * v)) :=
    mul_le_mul hcard (mul_le_mul_of_nonneg_right hcard hw0) (by positivity) (by norm_num)
  refine hI1.trans ((add_le_add h1 h2).trans ?_)
  set a1 := 1 / (t * (l : ℝ) ^ 2) * A with ha1
  set a2 := 1 / (κ ^ 2 * (l : ℝ) ^ 4) * A with ha2
  set a3 := sqn Ψ / (κ ^ 2 * (l : ℝ) ^ 2) with ha3
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have ha30 : 0 ≤ a3 := by positivity
  have e1 : u = 8 / 3 * a1 := by rw [hu, ha1]; field_simp
  have e2 : 1 / (4 * κ ^ 2) * v = 16 / 3 * a3 + 320 / 9 * a2 := by
    rw [hv, ha2, ha3]; field_simp; ring
  have e3 : siteConst * ((1 / (t * (l : ℝ) ^ 2) + 1 / (κ ^ 2 * (l : ℝ) ^ 4)) * A + a3) =
      600000 * (a1 + a2 + a3) := by rw [ha1, ha2]; unfold siteConst; ring
  rw [e1, e2, e3]
  linarith

end SquareTJ.Large31.Mean
