import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace CuadradosMagicos3x3.Nivel3.Seccion8_82

/--
Teorema #1176 del Índice Maestro de MILO (`obstruccion_cuadratica_primo_divide_G_m0_nueve`).
Extracto puro autocontenido de `FORMAL_N3/EscaleraEscapeM0NueveYUno_8_82.lean` (líneas 60--85).
-/
theorem obstruccion_cuadratica_primo_divide_G_m0_nueve
    (p G L0 N_star : ℕ)
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp17 : p ≠ 17)
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star)
    (hcopGN : Nat.Coprime G N_star)
    (hpG : p ∣ G) :
    IsSquare ((2 : ZMod p) * (N_star : ZMod p)) ∧ (N_star : ZMod p) ≠ 0 := by
  have _ := hp2
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpN : ¬ p ∣ N_star := fun h => hp.not_dvd_one (hcopGN ▸ Nat.dvd_gcd hpG h)
  have hNp_ne : (N_star : ZMod p) ≠ 0 := by
    intro h0; exact hpN ((ZMod.natCast_eq_zero_iff N_star p).mp h0)
  have h17_ne : (17 : ZMod p) ≠ 0 := by
    intro h0
    have h17p : p ∣ 17 := (ZMod.natCast_eq_zero_iff 17 p).mp h0
    have := ((by norm_num : Nat.Prime 17).dvd_iff_eq hp.ne_one).mp h17p
    exact hp17 this.symm
  have hZ : ((G ^ 2 + 8 * L0 ^ 2 : ℕ) : ZMod p) = ((289 * N_star : ℕ) : ZMod p) := by rw [hN]
  push_cast at hZ
  have hGp : (G : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff G p).mpr hpG
  rw [hGp] at hZ
  refine ⟨⟨4 * (L0 : ZMod p) / 17, ?_⟩, hNp_ne⟩
  field_simp [h17_ne]
  have h289 : (289 : ZMod p) = 17 ^ 2 := by norm_num
  rw [h289] at hZ
  linear_combination -2 * hZ

#print axioms obstruccion_cuadratica_primo_divide_G_m0_nueve

end CuadradosMagicos3x3.Nivel3.Seccion8_82
