-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PhysicalNear
public import FixedU.ChargeScale
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U t ξ : ℝ} {P : Setup d ν} {W : Plan P U}

def width (d : Dim) (ν ℓ : ℝ) := (ν / 4 * rhoStarConst d) * ℓ^d.toNat

def Ready (P : Setup d ν) (ξ t : ℝ) :=
  2 * (P.S+1) ≤ t ∧
  256 * P.C ≤ ξ * (ν / 4 * rhoStarConst d) * t ∧
  16 * (P.S+1) * (rhoStarConst d + 32) ≤ ξ * (ν / 4 * rhoStarConst d) * t ∧
  ∀ ℓ ≥ t, 3^d.toNat * 4 * Layout.fixedLoss P.D ℓ * ℓ^d.toNat ≤ ξ * P.weight

lemma ready (P : Setup d ν) (hν : 0 < ν) (hξ : 0 < ξ) :
    ∀ᶠ t : ℝ in atTop, Ready P ξ t := by
  have hr := Sec1.rhoStarConst_pos d
  have hp : 0 < ξ * (ν / 4 * rhoStarConst d) := by positivity
  have ht := tendsto_id.atTop_mul_const hp
  filter_upwards [eventually_ge_atTop (2*(P.S+1)),ht.eventually_ge_atTop (256 * P.C),
    ht.eventually_ge_atTop (16*(P.S+1)*(rhoStarConst d+32)),P.small_loss hξ]
    with t ht ha hb hc
  exact ⟨ht,(mul_comm _ t) ▸ ha,(mul_comm _ t) ▸ hb,hc⟩

lemma error_small {A ℓ : ℝ} (hν : 0 < ν) (hξ : 0 < ξ) (hl : 0 < ℓ) (ht : t ≤ ℓ)
    (hA : A ≤ ξ * (ν / 4 * rhoStarConst d) * t) :
    A * ℓ ^ (d.toNat-1) ≤ ξ * width d ν ℓ := by
  have hr := Sec1.rhoStarConst_pos d
  have h := hA.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine (mul_le_mul_of_nonneg_right h (pow_pos hl _).le).trans_eq ?_
  rw [mul_assoc _ ℓ,mul_comm ℓ,← pow_succ,Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide)]
  unfold width; ring

namespace Scale

variable (T : Scale W t)

lemma ell_pos : 0 < T.ℓ := by
  have h : 0 < W.base := (by linarith only [P.hs] : 0 < P.S).trans_le W.hbase.1
  exact mul_pos (Nat.cast_pos.mpr (T.positive _)) h

lemma base_small (ht : Ready P ξ t) : 2*W.q ≤ T.Q := by
  have hr := polaronR_pos d W.pos
  have hq : (W.q:ℝ) ≤ (P.S+1)*polaronR d U := (div_le_iff₀ hr).mp W.hbase.2
  have h := mul_le_mul_of_nonneg_right (ht.1.trans T.size.1) hr.le
  change 2*(P.S+1)*polaronR d U ≤ T.ℓ*polaronR d U at h
  rw [T.side_eq] at h
  exact_mod_cast (show 2*(W.q:ℝ) ≤ T.Q by linarith only [hq,h])

lemma qdiv : W.q ∣ T.Q := dvd_mul_left _ _

lemma width_pos (hν : 0 < ν) : 0 < width d ν T.ℓ :=
  mul_pos (mul_pos (by positivity) (Sec1.rhoStarConst_pos d)) (pow_pos T.ell_pos _)

def area (T : Scale W t) : ℝ := 16 * W.q * (T.Q:ℝ)^(d.toNat-1)

lemma area_nonneg : 0 ≤ T.area := by unfold area; positivity

lemma rotation_error (hν : 0 < ν) (hξ : 0 < ξ) (ht : Ready P ξ t) :
    P.C/U * (16 / W.q) * T.area ≤ ξ * width d ν T.ℓ := by
  have hr := polaronR_pos d W.pos
  have hq := W.hq
  have hu := W.pos
  have hc := P.hC
  have hℓ := T.ell_pos
  have hR : polaronR d U ^ (d.toNat-1) ≤ U := by
    have he := radius_identity d W.pos
    have h₁ := pow_le_pow_right₀ W.hR (Nat.sub_le d.toNat 1)
    have h₂ := le_mul_of_one_le_left (pow_pos hr d.toNat).le (one_le_pow₀ (n := 2) W.hR)
    linarith only [h₁,h₂,he,hu]
  refine le_trans ?_ (error_small hν hξ T.ell_pos T.size.1 ht.2.1)
  change P.C/U * (16 / W.q) * T.area ≤ 256 * P.C * T.ℓ ^ (d.toNat-1)
  rw [area,← T.side_eq,mul_pow]
  calc
    _ = (256 * P.C * T.ℓ^(d.toNat-1)) * (polaronR d U ^ (d.toNat-1) / U) := by
      field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hu).mpr hR)

lemma boundary_error (hν : 0 < ν) (hξ : 0 < ξ) (ht : Ready P ξ t)
    {L h : ℕ} [NeZero L] (hd : (h:ℝ) / volume d U L ≤ upper d P.b)
    {D : ℝ} (hD : D ≤ 16 * volume d U L) :
    T.area * ((h:ℝ)+2*D) ≤ torusSites d L * ξ * width d ν T.ℓ := by
  have hr := polaronR_pos d W.pos
  have hρ := Sec1.rhoStarConst_pos d
  have hn := torusSites_pos_real d (L := L)
  have hv : 0 < volume d U L := div_pos hn (pow_pos hr _)
  have hh : (h:ℝ) ≤ rhoStarConst d * volume d U L :=
    (div_le_iff₀ hv).mp (hd.trans (mul_le_of_le_one_left hρ.le (by linarith only [P.hb.1])))
  have hq : (W.q:ℝ) ≤ (P.S+1)*polaronR d U := (div_le_iff₀ hr).mp W.hbase.2
  have ha := error_small hν hξ T.ell_pos T.size.1 ht.2.2.1
  change 16*(P.S+1)*(rhoStarConst d+32)*T.ℓ^(d.toNat-1) ≤ _ at ha
  have he : polaronR d U * polaronR d U ^ (d.toNat-1) * volume d U L = torusSites d L := by
    rw [mul_comm (polaronR d U),← pow_succ,Nat.sub_add_cancel
      (show 1 ≤ d.toNat by cases d <;> decide),volume,mul_div_cancel₀ _ (pow_pos hr _).ne']
  have hℓ := T.ell_pos
  rw [area,← T.side_eq,mul_pow]
  calc
    _ ≤ 16 * ((P.S+1)*polaronR d U) * (T.ℓ^(d.toNat-1) * polaronR d U^(d.toNat-1)) *
        ((rhoStarConst d + 32) * volume d U L) := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (show (h:ℝ) + 2*D ≤ (rhoStarConst d + 32) * volume d U L by linarith only [hh,hD])
        (by positivity))
      gcongr
    _ = (16*(P.S+1)*(rhoStarConst d+32)*T.ℓ^(d.toNat-1)) *
        (polaronR d U * polaronR d U ^ (d.toNat-1) * volume d U L) := by ring
    _ ≤ _ := by rw [he]; linarith only [mul_le_mul_of_nonneg_right ha hn.le]

end Scale

end ExactHubbard.Space
