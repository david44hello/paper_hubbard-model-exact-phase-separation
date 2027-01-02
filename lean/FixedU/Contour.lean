-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Potential
public import WeakExchange.LeafLaw
public import FixedU.Witness
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace
open HubbardSurface

variable {d : Dim} {L q : ℕ} [NeZero L]

def vacant (X : Finset (V d L × Fin 2)) : SetOfSites d L :=
  Finset.univ.filter fun x => (x, (0 : Fin 2)) ∉ X ∧ (x, (1 : Fin 2)) ∉ X

def maskHoles (w : SetOfSites d L → ℝ) (ψ : Vec d L) : Vec d L :=
  WithLp.toLp 2 fun X => (w (vacant (d := d) X) : ℂ) * ψ X

theorem mask_sector {h : ℕ} {ψ : Vec d L} (hp : ψ ∈ sectorP d L h)
    (w : SetOfSites d L → ℝ) : maskHoles (d := d) w ψ ∈ sectorP d L h := by
  exact ⟨fun X hx => by simp [maskHoles,hp.1 X hx], fun X hx => by simp [maskHoles,hp.2 X hx]⟩

structure Reading (d : Dim) (L q : ℕ) [NeZero L] where
  grid : Grid d L q
  count : ℕ
  amplitudes : Fin count → SetOfSites d L → ℝ
  labels : Fin count → V d L → Kind
  complete : ∀ X, ∑ i, amplitudes i X ^ 2 = 1

namespace Reading

variable (r : Reading d L q)

def leaf (ψ : Vec d L) (i : Fin r.count) := maskHoles (d := d) (r.amplitudes i) ψ

theorem sum_mass (ψ : Vec d L) :
    ∑ i, ‖r.leaf ψ i‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [leaf, maskHoles, WithLp.ofLp_toLp, norm_mul, Complex.norm_real, mul_pow,
    Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, r.complete, one_mul]

def legal (J b : ℝ) (M : ℕ) : Prop :=
  ∀ i, (∀ X, r.amplitudes i X ≠ 0 →
    ∀ a ∈ corners d L q, r.grid.fits J b (r.labels i a) a X) ∧
    ∀ a ∈ corners d L q, ¬ (r.labels i a).rich →
      ∀ z ∈ corners d L q, near (d := d) q M a z → r.labels i z ≠ .unread

def pay (J : ℝ) (i : Fin r.count) (ψ : Vec d L) : ℝ :=
  ∑ X, ‖ψ X‖ ^ 2 * r.grid.pay J (r.labels i) (vacant (d := d) X)

def avgPay (J : ℝ) (ψ : Vec d L) : ℝ := ∑ i, r.pay J i (r.leaf ψ i)

def nonfull (ψ : Vec d L) : ℝ :=
  ∑ i, Grid.nonfull d L q (r.labels i) * ‖r.leaf ψ i‖ ^ 2

theorem pay_nonneg {J : ℝ} (hj : 0 < J) (ψ : Vec d L) : 0 ≤ r.avgPay J ψ := by
  have hr := polaronR_pos d (show 0 < 4 / J by positivity)
  have hρ := Sec1.rhoStarConst_pos d
  have hocc (a : Sites d L) (X : Finset (Sites d L)) : 0 ≤ r.grid.occ J a X := by
    have hn : 0 ≤ blockCount (r.grid.χ a) X := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold Grid.occ width
    positivity
  unfold avgPay pay
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun X _ => mul_nonneg (sq_nonneg _) ?_
  unfold Grid.pay
  dsimp only
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun a _ => ?_)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ => ?_)) ?_
  · split <;> [exact add_nonneg zero_le_one (hocc _ _); exact le_rfl]
  · split <;> norm_num
  · unfold width
    positivity

end Reading

/-- The finite-volume subtraction is the exact undoped energy, in lattice units.
Dividing this form by N gives the excess energy per site minus m times density. -/
def grandZ (Z : Perturbation d) (J m : ℝ) (h : ℕ) (ψ : Vec d L) : ℝ :=
  (⟪ψ, Z.ham J L ψ⟫_ℂ).re +
    (2 * d.toReal * h - Z.F J L 0 - m * h) * ‖ψ‖ ^ 2

/-- The finite estimate of Proposition 3.5 before averaging over leaves. -/
def ChainAt (Z : Perturbation d) (J m c a : ℝ) (r : Reading d L q) : Prop :=
  ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorP d L h,
    (∑ i, grandZ Z J m h (r.leaf ψ i)) - c * r.avgPay J ψ ≤
      grandZ Z J m h ψ + a * torusSites d L * ‖ψ‖ ^ 2

/-- The finite leaf estimate of Proposition 3.6, homogeneous in the vector.
Every vector supported on that leaf is included. -/
def FloorAt (Z : Perturbation d) (J m p c η : ℝ) (r : Reading d L q) : Prop :=
  ∀ i : Fin r.count, ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorP d L h,
    (∀ X, r.amplitudes i (vacant (d := d) X) = 0 → ψ X = 0) →
    (-p * (torusSites d L - Grid.nonfull d L q (r.labels i)) -
      η * torusSites d L) * ‖ψ‖ ^ 2 + 2 * c * r.pay J i ψ ≤ grandZ Z J m h ψ

def BalanceAt (Z : Perturbation d) (J m p c a η : ℝ) (r : Reading d L q) : Prop :=
  ∀ h ≤ torusSites d L, ∀ ψ ∈ sectorP d L h,
    p * r.nonfull ψ + c * r.avgPay J ψ ≤ grandZ Z J m h ψ +
      (p + a + η) * torusSites d L * ‖ψ‖ ^ 2

theorem contour_pure {Z : Perturbation d} {J m p c a η : ℝ} {r : Reading d L q}
    (hr : ChainAt Z J m c a r) (hf : FloorAt Z J m p c η r) :
    BalanceAt Z J m p c a η r := by
  intro h hh ψ hψ
  have each (i : Fin r.count) :
      (-p - η) * torusSites d L * ‖r.leaf ψ i‖^2 +
      p * (Grid.nonfull d L q (r.labels i) * ‖r.leaf ψ i‖^2) +
      2*c*r.pay J i (r.leaf ψ i) ≤ grandZ Z J m h (r.leaf ψ i) := by
    have bound := hf i h hh _ (mask_sector hψ (r.amplitudes i))
      (fun X hx => by simp [maskHoles,hx])
    unfold Reading.leaf
    linarith only [bound]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_mass] at total
  have upper := hr h hh ψ hψ
  unfold Reading.avgPay at upper
  unfold Reading.nonfull Reading.avgPay
  linarith only [upper,total]

/-- Finite mixtures of sector vectors include every projected density matrix
after dephasing the total charge. Norms carry the statistical weights. -/
structure Ensemble (d : Dim) (L : ℕ) [NeZero L] (n : ℕ) where
  holes : Fin n → ℕ
  vectors : Fin n → Vec d L
  valid : ∀ j, holes j ≤ torusSites d L
  support : ∀ j, vectors j ∈ sectorP d L (holes j)
  mass : ∑ j, ‖vectors j‖ ^ 2 = 1

theorem contour_ensemble {Z : Perturbation d} {J m p c a η : ℝ} {r : Reading d L q}
    (hr : ChainAt Z J m c a r) (hf : FloorAt Z J m p c η r)
    {n : ℕ} (g : Ensemble d L n) :
    p * (∑ j, r.nonfull (g.vectors j)) + c * (∑ j, r.avgPay J (g.vectors j)) ≤
    (∑ j, grandZ Z J m (g.holes j) (g.vectors j)) + (p + a + η) * torusSites d L := by
  have hb := contour_pure hr hf
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => hb _ (g.valid j) _ (g.support j))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, g.mass, mul_one] using h

end FixedU
