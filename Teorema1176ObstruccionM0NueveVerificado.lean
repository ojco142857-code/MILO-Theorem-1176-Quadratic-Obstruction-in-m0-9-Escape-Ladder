import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace CuadradosMagicos3x3.Teorema1176

/--
Teorema #1176 del Índice Maestro de MILO (`obstruccion_cuadratica_primo_divide_G_m0_nueve`,
Sección 8.82, `FORMAL_N3/EscaleraEscapeM0NueveYUno_8_82.lean` líneas 60--85).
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

/--
Motor 1 (Refinamiento explícito: raíz no nula `r = 4 * L0 / 17` y `p ∤ L0`):
Bajo las hipótesis del Teorema #1176, no solo `2 * N_*` es cuadrado no nulo en `ZMod p`,
sino que `r = 4 * L0 / 17` es explícitamente una raíz no nula y `¬ p ∣ L0`.
-/
theorem refinamiento_raiz_explicita_y_no_dvd_L0
    (p G L0 N_star : ℕ)
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp17 : p ≠ 17)
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star)
    (hcopGN : Nat.Coprime G N_star)
    (hpG : p ∣ G) :
    (∃ r : ZMod p,
      (17 : ZMod p) * r = 4 * (L0 : ZMod p) ∧
      r * r = (2 : ZMod p) * (N_star : ZMod p) ∧
      r ≠ 0) ∧
    ¬ p ∣ L0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpN : ¬ p ∣ N_star := fun h => hp.not_dvd_one (hcopGN ▸ Nat.dvd_gcd hpG h)
  have hNp_ne : (N_star : ZMod p) ≠ 0 := by
    intro h0; exact hpN ((ZMod.natCast_eq_zero_iff N_star p).mp h0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp h2p
    exact hp2 this.symm
  have h17_ne : (17 : ZMod p) ≠ 0 := by
    intro h0
    have h17p : p ∣ 17 := (ZMod.natCast_eq_zero_iff 17 p).mp h0
    have := ((by norm_num : Nat.Prime 17).dvd_iff_eq hp.ne_one).mp h17p
    exact hp17 this.symm
  have hZ : ((G ^ 2 + 8 * L0 ^ 2 : ℕ) : ZMod p) = ((289 * N_star : ℕ) : ZMod p) := by rw [hN]
  push_cast at hZ
  have hGp : (G : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff G p).mpr hpG
  rw [hGp] at hZ
  let r : ZMod p := 4 * (L0 : ZMod p) / 17
  have h17r : (17 : ZMod p) * r = 4 * (L0 : ZMod p) := by
    dsimp [r]
    exact mul_div_cancel₀ _ h17_ne
  have hrr : r * r = (2 : ZMod p) * (N_star : ZMod p) := by
    dsimp [r]
    field_simp [h17_ne]
    have h289 : (289 : ZMod p) = 17 ^ 2 := by norm_num
    rw [h289] at hZ
    linear_combination 2 * hZ
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul] at hrr
    exact mul_ne_zero h2_ne hNp_ne hrr.symm
  have hpL0 : ¬ p ∣ L0 := by
    intro hdiv
    have hL0 : (L0 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff L0 p).mpr hdiv
    have h17r0 : (17 : ZMod p) * r = 0 := by rw [h17r, hL0, mul_zero]
    exact hr_ne ((mul_eq_zero.mp h17r0).resolve_left h17_ne)
  exact ⟨⟨r, h17r, hrr, hr_ne⟩, hpL0⟩

private theorem no_2_mul_sq_5 (n : ZMod 5) (h : IsSquare n) (hn : n ≠ 0) :
    ¬ IsSquare ((2 : ZMod 5) * n) := by revert n h hn; decide

private theorem no_2_mul_sq_29 (n : ZMod 29) (h : IsSquare n) (hn : n ≠ 0) :
    ¬ IsSquare ((2 : ZMod 29) * n) := by revert n h hn; decide

private theorem no_2_mul_sq_37 (n : ZMod 37) (h : IsSquare n) (hn : n ≠ 0) :
    ¬ IsSquare ((2 : ZMod 37) * n) := by revert n h hn; decide

private theorem no_2_mul_nsq_41 (n : ZMod 41) (h : ¬ IsSquare n) :
    ¬ IsSquare ((2 : ZMod 41) * n) := by revert n h; decide

/--
Motor 2 (Exclusiones sobre los cuatro primos de escape `{5, 29, 37, 41}` de la Sección 8.82):
Aplicación directa del Teorema #1176 al carácter cuadrático de `2` módulo `5, 29, 37` (no cuadrado)
y módulo `41` (cuadrado).
-/
theorem exclusiones_escalera_5_29_37_41
    (G L0 N_star : ℕ)
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star)
    (hcopGN : Nat.Coprime G N_star) :
    (IsSquare (N_star : ZMod 5) → ¬ 5 ∣ G) ∧
    (IsSquare (N_star : ZMod 29) → ¬ 29 ∣ G) ∧
    (IsSquare (N_star : ZMod 37) → ¬ 37 ∣ G) ∧
    (¬ IsSquare (N_star : ZMod 41) → ¬ 41 ∣ G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsq h5
    obtain ⟨h2N, hne⟩ := obstruccion_cuadratica_primo_divide_G_m0_nueve 5 G L0 N_star
      (by norm_num) (by norm_num) (by norm_num) hN hcopGN h5
    exact no_2_mul_sq_5 (N_star : ZMod 5) hsq hne h2N
  · intro hsq h29
    obtain ⟨h2N, hne⟩ := obstruccion_cuadratica_primo_divide_G_m0_nueve 29 G L0 N_star
      (by norm_num) (by norm_num) (by norm_num) hN hcopGN h29
    exact no_2_mul_sq_29 (N_star : ZMod 29) hsq hne h2N
  · intro hsq h37
    obtain ⟨h2N, hne⟩ := obstruccion_cuadratica_primo_divide_G_m0_nueve 37 G L0 N_star
      (by norm_num) (by norm_num) (by norm_num) hN hcopGN h37
    exact no_2_mul_sq_37 (N_star : ZMod 37) hsq hne h2N
  · intro hnsq h41
    obtain ⟨h2N, _⟩ := obstruccion_cuadratica_primo_divide_G_m0_nueve 41 G L0 N_star
      (by norm_num) (by norm_num) (by norm_num) hN hcopGN h41
    exact no_2_mul_nsq_41 (N_star : ZMod 41) hnsq h2N

/--
Motor 3 (Generalización a cualquier coeficiente cuadrático `c^2` con `p ∤ c`):
Si `p` es primo, `¬ p ∣ c`, `G^2 + 8 * L0^2 = c^2 * N_*`, `Nat.Coprime G N_*` y `p ∣ G`,
entonces `IsSquare (2 * N_* : ZMod p) ∧ (N_* : ZMod p) ≠ 0`.
-/
theorem generalizacion_obstruccion_cuadratica_m0_nueve
    (p c G L0 N_star : ℕ)
    (hp : Nat.Prime p) (hpc : ¬ p ∣ c)
    (hN : G ^ 2 + 8 * L0 ^ 2 = c ^ 2 * N_star)
    (hcopGN : Nat.Coprime G N_star)
    (hpG : p ∣ G) :
    IsSquare ((2 : ZMod p) * (N_star : ZMod p)) ∧ (N_star : ZMod p) ≠ 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpN : ¬ p ∣ N_star := fun h => hp.not_dvd_one (hcopGN ▸ Nat.dvd_gcd hpG h)
  have hNp_ne : (N_star : ZMod p) ≠ 0 := by
    intro h0; exact hpN ((ZMod.natCast_eq_zero_iff N_star p).mp h0)
  have hc_ne : (c : ZMod p) ≠ 0 := by
    intro h0; exact hpc ((ZMod.natCast_eq_zero_iff c p).mp h0)
  have hZ : ((G ^ 2 + 8 * L0 ^ 2 : ℕ) : ZMod p) = ((c ^ 2 * N_star : ℕ) : ZMod p) := by rw [hN]
  push_cast at hZ
  have hGp : (G : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff G p).mpr hpG
  rw [hGp] at hZ
  refine ⟨⟨4 * (L0 : ZMod p) / (c : ZMod p), ?_⟩, hNp_ne⟩
  field_simp [hc_ne]
  linear_combination -2 * hZ

/--
Motor 4 (Necesidad estricta de las hipótesis `p ≠ 17` y `Nat.Coprime G N_*`):
1. Sin `p ≠ 17`: `(p, G, L0, N_*) = (17, 17, 51, 73)` cumple `17^2 + 8*51^2 = 289*73`,
   `Nat.Coprime 17 73`, `17 ∣ 17`, pero `¬ IsSquare (2 * 73 : ZMod 17)`.
2. Sin `Nat.Coprime G N_*`: `(p, G, L0, N_*) = (5, 85, 85, 225)` cumple `85^2 + 8*85^2 = 289*225`,
   `5 ∣ 85`, pero `(225 : ZMod 5) = 0`.
-/
theorem necesidad_hipotesis_teorema_1176 :
    (17 ^ 2 + 8 * 51 ^ 2 = 289 * 73 ∧ Nat.Coprime 17 73 ∧ 17 ∣ 17 ∧
      ¬ IsSquare ((2 : ZMod 17) * (73 : ZMod 17))) ∧
    (85 ^ 2 + 8 * 85 ^ 2 = 289 * 225 ∧ 5 ∣ 85 ∧ (225 : ZMod 5) = 0) := by
  refine ⟨⟨by norm_num, by decide, dvd_refl 17, by decide⟩,
    ⟨by norm_num, ⟨17, by norm_num⟩, by decide⟩⟩

/--
Teorema Maestro integrado del Teorema #1176 (`obstruccion_cuadratica_primo_divide_G_m0_nueve`):
Reúne el extracto puro, la raíz explícita no nula con `p ∤ L0`, las exclusiones sobre los
cuatro primos `{5, 29, 37, 41}`, la generalización a `c^2` y los testigos de necesidad.
-/
theorem teorema_1176_maestro :
    (∀ p G L0 N_star : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 17 →
      G ^ 2 + 8 * L0 ^ 2 = 289 * N_star → Nat.Coprime G N_star → p ∣ G →
      IsSquare ((2 : ZMod p) * (N_star : ZMod p)) ∧ (N_star : ZMod p) ≠ 0 ∧ ¬ p ∣ L0) ∧
    (∀ G L0 N_star : ℕ, G ^ 2 + 8 * L0 ^ 2 = 289 * N_star → Nat.Coprime G N_star →
      (IsSquare (N_star : ZMod 5) → ¬ 5 ∣ G) ∧
      (IsSquare (N_star : ZMod 29) → ¬ 29 ∣ G) ∧
      (IsSquare (N_star : ZMod 37) → ¬ 37 ∣ G) ∧
      (¬ IsSquare (N_star : ZMod 41) → ¬ 41 ∣ G)) ∧
    (∀ p c G L0 N_star : ℕ, Nat.Prime p → ¬ p ∣ c →
      G ^ 2 + 8 * L0 ^ 2 = c ^ 2 * N_star → Nat.Coprime G N_star → p ∣ G →
      IsSquare ((2 : ZMod p) * (N_star : ZMod p)) ∧ (N_star : ZMod p) ≠ 0) ∧
    ((17 ^ 2 + 8 * 51 ^ 2 = 289 * 73 ∧ ¬ IsSquare ((2 : ZMod 17) * (73 : ZMod 17))) ∧
     (85 ^ 2 + 8 * 85 ^ 2 = 289 * 225 ∧ (225 : ZMod 5) = 0)) := by
  refine ⟨?_, exclusiones_escalera_5_29_37_41, generalizacion_obstruccion_cuadratica_m0_nueve, ?_⟩
  · intro p G L0 N_star hp hp2 hp17 hN hcop hpG
    obtain ⟨hsq, hne⟩ := obstruccion_cuadratica_primo_divide_G_m0_nueve p G L0 N_star hp hp2 hp17 hN hcop hpG
    have hL0 := (refinamiento_raiz_explicita_y_no_dvd_L0 p G L0 N_star hp hp2 hp17 hN hcop hpG).2
    exact ⟨hsq, hne, hL0⟩
  · have hn := necesidad_hipotesis_teorema_1176
    exact ⟨⟨hn.1.1, hn.1.2.2.2⟩, ⟨hn.2.1, hn.2.2.2⟩⟩

#print axioms obstruccion_cuadratica_primo_divide_G_m0_nueve
#print axioms refinamiento_raiz_explicita_y_no_dvd_L0
#print axioms exclusiones_escalera_5_29_37_41
#print axioms generalizacion_obstruccion_cuadratica_m0_nueve
#print axioms necesidad_hipotesis_teorema_1176
#print axioms teorema_1176_maestro

end CuadradosMagicos3x3.Teorema1176
