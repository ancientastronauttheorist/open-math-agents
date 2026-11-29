import OMAStatements.S_oeis_a214973
import Mathlib

namespace OeisA214973

open OMA.S_oeis_a214973

open Classical

/-! ### Part M: mechanics of the greedy count -/

private lemma m_B_one : B 1 := ⟨Nat.one_pos, Or.inl ⟨1, by simp⟩⟩

private lemma m_fg_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Nat.findGreatest B m :=
  Nat.le_findGreatest hm m_B_one

private lemma m_greedy_eq (m : ℕ) : ∀ f₁ f₂ : ℕ, m ≤ f₁ → m ≤ f₂ → greedy f₁ m = greedy f₂ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f₁ f₂ h₁ h₂
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      cases f₁ <;> cases f₂ <;> simp [greedy]
    · obtain ⟨g₁, rfl⟩ : ∃ g, f₁ = g + 1 := ⟨f₁ - 1, by omega⟩
      obtain ⟨g₂, rfl⟩ : ∃ g, f₂ = g + 1 := ⟨f₂ - 1, by omega⟩
      have hfg := m_fg_pos (m := m) hpos
      have hlt : m - Nat.findGreatest B m < m := by omega
      simp only [greedy, if_neg (by omega : m ≠ 0)]
      rw [ih _ hlt g₁ g₂ (by omega) (by omega)]

lemma greedy_fuel (f m : ℕ) (h : m ≤ f) : greedy f m = greedy m m :=
  m_greedy_eq m f m h le_rfl

lemma a_zero : a 0 = 0 := by
  simp [a, greedy]

lemma a_step (m : ℕ) (hm : 1 ≤ m) : a m = 1 + a (m - Nat.findGreatest B m) := by
  have hfg := m_fg_pos hm
  have hlt : m - Nat.findGreatest B m < m := by omega
  obtain ⟨g, rfl⟩ : ∃ g, m = g + 1 := ⟨m - 1, by omega⟩
  unfold a
  rw [greedy, if_neg (by omega)]
  congr 1
  exact greedy_fuel _ _ (by omega)

lemma fg_le (m : ℕ) : Nat.findGreatest B m ≤ m :=
  Nat.findGreatest_le m

lemma le_fg {m c : ℕ} (hc : B c) (hcm : c ≤ m) : c ≤ Nat.findGreatest B m :=
  Nat.le_findGreatest hcm hc

lemma B_fg {m : ℕ} (hm : 1 ≤ m) : B (Nat.findGreatest B m) :=
  Nat.findGreatest_spec (P := B) hm m_B_one

lemma B_fib (k : ℕ) (hk : 1 ≤ k) : B (Nat.fib k) :=
  ⟨Nat.fib_pos.mpr hk, Or.inl ⟨k, rfl⟩⟩

/-! ### Part F: Fibonacci / Lucas identities -/

private lemma f_pairL : ∀ k : ℕ, L (k + 1) = Nat.fib k + Nat.fib (k + 2) ∧
    L (k + 2) = Nat.fib (k + 1) + Nat.fib (k + 3) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h : L (k + 3) = L (k + 2) + L (k + 1) := rfl
    have e1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two (n := k + 2)
    have e2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two (n := k + 1)
    have e3 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two (n := k)
    show L (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 4)
    rw [h, ih.1, ih.2]
    omega

lemma L_eq (k : ℕ) : L (k + 1) = Nat.fib k + Nat.fib (k + 2) := (f_pairL k).1

private lemma f_par : ∀ n : ℕ, Nat.fib (3 * n + 1) % 2 = 1 ∧ Nat.fib (3 * n + 2) % 2 = 1 ∧
    Nat.fib (3 * n + 3) % 2 = 0 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have e1 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) :=
      Nat.fib_add_two (n := 3 * n + 2)
    have e2 : Nat.fib (3 * n + 5) = Nat.fib (3 * n + 3) + Nat.fib (3 * n + 4) :=
      Nat.fib_add_two (n := 3 * n + 3)
    have e3 : Nat.fib (3 * n + 6) = Nat.fib (3 * n + 4) + Nat.fib (3 * n + 5) :=
      Nat.fib_add_two (n := 3 * n + 4)
    have a1 : 3 * (n + 1) + 1 = 3 * n + 4 := by ring
    have a2 : 3 * (n + 1) + 2 = 3 * n + 5 := by ring
    have a3 : 3 * (n + 1) + 3 = 3 * n + 6 := by ring
    rw [a1, a2, a3]
    omega

private lemma f_A (n : ℕ) : 2 * A049651 n + 1 = Nat.fib (3 * n + 1) := by
  unfold A049651
  have := (f_par n).1
  omega

lemma A_one : A049651 1 = 1 := by
  decide +kernel

lemma A_rec (n : ℕ) (hn : 1 ≤ n) : A049651 (n + 1) = Nat.fib (3 * n + 2) + A049651 n := by
  have h1 := f_A (n + 1)
  have h2 := f_A n
  have e1 : Nat.fib (3 * n + 4) = Nat.fib (3 * n + 2) + Nat.fib (3 * n + 3) :=
    Nat.fib_add_two (n := 3 * n + 2)
  have e2 : Nat.fib (3 * n + 3) = Nat.fib (3 * n + 1) + Nat.fib (3 * n + 2) :=
    Nat.fib_add_two (n := 3 * n + 1)
  have a1 : 3 * (n + 1) + 1 = 3 * n + 4 := by ring
  rw [a1] at h1
  omega

lemma A_lt_fib (n : ℕ) (hn : 1 ≤ n) : A049651 n < Nat.fib (3 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := f_A (m + 1)
  have e1 : Nat.fib (3 * m + 4) = Nat.fib (3 * m + 2) + Nat.fib (3 * m + 3) :=
    Nat.fib_add_two (n := 3 * m + 2)
  have e2 : Nat.fib (3 * m + 3) = Nat.fib (3 * m + 1) + Nat.fib (3 * m + 2) :=
    Nat.fib_add_two (n := 3 * m + 1)
  have p := (Nat.fib_pos (n := 3 * m + 1)).mpr (by omega)
  have a1 : 3 * (m + 1) + 1 = 3 * m + 4 := by ring
  have a2 : 3 * (m + 1) = 3 * m + 3 := by ring
  rw [a1] at h1
  rw [a2]
  omega

lemma fib_le_A (n : ℕ) (hn : 1 ≤ n) : Nat.fib (3 * n - 1) ≤ A049651 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := f_A (m + 1)
  have e1 : Nat.fib (3 * m + 4) = Nat.fib (3 * m + 2) + Nat.fib (3 * m + 3) :=
    Nat.fib_add_two (n := 3 * m + 2)
  have e2 : Nat.fib (3 * m + 3) = Nat.fib (3 * m + 1) + Nat.fib (3 * m + 2) :=
    Nat.fib_add_two (n := 3 * m + 1)
  have p := (Nat.fib_pos (n := 3 * m + 1)).mpr (by omega)
  have a1 : 3 * (m + 1) + 1 = 3 * m + 4 := by ring
  have a2 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
  rw [a1] at h1
  rw [a2]
  omega

lemma A_lt_L (n : ℕ) (hn : 1 ≤ n) : A049651 (n + 1) < L (3 * n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := A_rec (m + 1) (by omega)
  have h2 := A_lt_fib (m + 1) (by omega)
  have h3 := L_eq (3 * m + 3)
  have a1 : 3 * (m + 1) + 2 = 3 * m + 5 := by ring
  have a2 : 3 * (m + 1) = 3 * m + 3 := by ring
  have a3 : 3 * (m + 1) + 1 = 3 * m + 3 + 1 := by ring
  rw [a1] at h1
  rw [a2] at h2
  have a4 : 3 * m + 3 + 2 = 3 * m + 5 := by ring
  rw [a4] at h3
  rw [a3]
  omega

/-! ### Part K: the two key lemmas -/

private lemma k_L_pos2 (k : ℕ) : 0 < L k ∧ 0 < L (k + 1) := by
  induction k with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have e : L (j + 2) = L (j + 1) + L j := rfl
    rw [e]; omega

private lemma k_L_pos (k : ℕ) : 0 < L k := (k_L_pos2 k).1

private lemma k_L_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : L a ≤ L b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    have e : L (j + 1 + 1) = L (j + 1) + L j := rfl
    rw [e]; omega

private lemma k_B_L (k : ℕ) : B (L k) := ⟨k_L_pos k, Or.inr ⟨k, rfl⟩⟩

private lemma k_cover (i : ℕ) : ∀ m : ℕ, 1 ≤ m → m < Nat.fib (i + 4) →
    ∃ c, B c ∧ c ≤ m ∧ m - c < Nat.fib (i + 1) := by
  induction i with
  | zero =>
    intro m hm1 hm
    have h4 : Nat.fib 4 = 3 := by decide
    rw [h4] at hm
    have h1 : Nat.fib 1 = 1 := by decide
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · exact ⟨1, h1 ▸ B_fib 1 le_rfl, le_rfl, by simp⟩
    · have h3 : Nat.fib 3 = 2 := by decide
      exact ⟨2, h3 ▸ B_fib 3 (by norm_num), le_rfl, by simp⟩
  | succ i ih =>
    intro m hm1 hm
    have f5 : Nat.fib (i + 1 + 4) = Nat.fib (i + 3) + Nat.fib (i + 4) := Nat.fib_add_two
    have f3 : Nat.fib (i + 3) = Nat.fib (i + 1) + Nat.fib (i + 2) := Nat.fib_add_two
    have fle : Nat.fib (i + 1) ≤ Nat.fib (i + 2) := Nat.fib_le_fib_succ
    have hL : L (i + 3) = Nat.fib (i + 2) + Nat.fib (i + 4) := L_eq (i + 2)
    have hm' : m < Nat.fib (i + 3) + Nat.fib (i + 4) := f5 ▸ hm
    show ∃ c, B c ∧ c ≤ m ∧ m - c < Nat.fib (i + 2)
    by_cases h1 : m < Nat.fib (i + 4)
    · obtain ⟨c, hc, hcm, hlt⟩ := ih m hm1 h1
      exact ⟨c, hc, hcm, by omega⟩
    · by_cases h2 : m < L (i + 3)
      · exact ⟨Nat.fib (i + 4), B_fib _ (by omega), by omega, by omega⟩
      · exact ⟨L (i + 3), k_B_L _, by omega, by omega⟩

/-- No basis element lies in `(F(3n+2), A(n+1)]`. -/
lemma no_basis_between (n : ℕ) (hn : 1 ≤ n) {x : ℕ} (hx : B x) (h1 : Nat.fib (3 * n + 2) < x) :
    A049651 (n + 1) < x := by
  obtain ⟨_, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hx
  · have hk : 3 * (n + 1) ≤ k := by
      by_contra hk
      have := Nat.fib_mono (show k ≤ 3 * n + 2 by omega)
      omega
    have h2 := A_lt_fib (n + 1) (by omega)
    have h3 := Nat.fib_mono hk
    omega
  · have hk : 3 * n + 1 ≤ k := by
      by_contra hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h5 : Nat.fib 5 = 5 := by decide
        have := Nat.fib_mono (show 5 ≤ 3 * n + 2 by omega)
        have hL0 : L 0 = 2 := rfl
        omega
      · have hm := k_L_mono hk0 (show k ≤ 3 * n by omega)
        have hL : L (3 * n - 1 + 1) = Nat.fib (3 * n - 1) + Nat.fib (3 * n - 1 + 2) :=
          L_eq (3 * n - 1)
        have e1 : 3 * n - 1 + 1 = 3 * n := by omega
        have e2 : 3 * n - 1 + 2 = 3 * n + 1 := by omega
        rw [e1, e2] at hL
        have hf : Nat.fib (3 * n - 1) ≤ Nat.fib (3 * n) := Nat.fib_mono (by omega)
        have hf2 : Nat.fib (3 * n + 2) = Nat.fib (3 * n) + Nat.fib (3 * n + 1) := Nat.fib_add_two
        omega
    have h2 := A_lt_L n hn
    have h3 := k_L_mono (show 1 ≤ 3 * n + 1 by omega) hk
    omega

/-- Below `F(3n+2)`, one greedy step leaves a remainder smaller than `A(n)`. -/
lemma rem_small (n : ℕ) (hn : 1 ≤ n) {m : ℕ} (hm1 : 1 ≤ m) (hm : m < Nat.fib (3 * n + 2)) :
    m - Nat.findGreatest B m < A049651 n := by
  obtain ⟨i, hi⟩ : ∃ i, 3 * n = i + 2 := ⟨3 * n - 2, by omega⟩
  have e1 : 3 * n + 2 = i + 4 := by omega
  have e2 : 3 * n - 1 = i + 1 := by omega
  rw [e1] at hm
  obtain ⟨c, hc, hcm, hlt⟩ := k_cover i m hm1 hm
  have h1 := le_fg hc hcm
  have h2 := fg_le m
  have h3 := fib_le_A n hn
  rw [e2] at h3
  omega

/-! ### Part P: the main induction -/

lemma main_ind (n : ℕ) (hn : 1 ≤ n) :
    a (A049651 n) = n ∧ ∀ m : ℕ, 1 ≤ m → m < A049651 n → a m < n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [A_one]
    have h1 : Nat.findGreatest B 1 = 1 := by
      have := fg_le 1
      have := le_fg (m := 1) (B_fib 1 le_rfl) (by simp)
      simp at *
      omega
    refine ⟨?_, fun m hm1 hm => by omega⟩
    rw [a_step 1 le_rfl, h1]
    simp [a_zero]
  | succ n hn ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hrec := A_rec n hn
    have hfpos : 0 < Nat.fib (3 * n + 2) := Nat.fib_pos.mpr (by omega)
    have hB : B (Nat.fib (3 * n + 2)) := B_fib _ (by omega)
    have hN : 1 ≤ A049651 (n + 1) := by omega
    have hg1 : Nat.fib (3 * n + 2) ≤ Nat.findGreatest B (A049651 (n + 1)) :=
      le_fg hB (by omega)
    have hg2 : Nat.findGreatest B (A049651 (n + 1)) ≤ Nat.fib (3 * n + 2) := by
      by_contra hc
      have hc' : Nat.fib (3 * n + 2) < Nat.findGreatest B (A049651 (n + 1)) := by omega
      have := no_basis_between n hn (B_fg hN) hc'
      have := fg_le (A049651 (n + 1))
      omega
    have hg : Nat.findGreatest B (A049651 (n + 1)) = Nat.fib (3 * n + 2) := le_antisymm hg2 hg1
    refine ⟨?_, ?_⟩
    · rw [a_step _ hN, hg]
      have : A049651 (n + 1) - Nat.fib (3 * n + 2) = A049651 n := by omega
      rw [this, ih1]
      omega
    · intro m hm1 hm
      rw [a_step m hm1]
      suffices h : a (m - Nat.findGreatest B m) < n by omega
      by_cases hr : m - Nat.findGreatest B m = 0
      · rw [hr, a_zero]; omega
      · have hlt : m - Nat.findGreatest B m < A049651 n := by
          by_cases hc : Nat.fib (3 * n + 2) ≤ m
          · have := le_fg hB hc
            omega
          · exact rem_small n hn hm1 (by omega)
        exact ih2 _ (by omega) hlt

end OeisA214973

theorem OMA.solution : type_of% @OMA.S_oeis_a214973.main := fun n hn =>
  ⟨(OeisA214973.main_ind n hn).1, fun m hm1 hm => ((OeisA214973.main_ind n hn).2 m hm1 hm).ne⟩
