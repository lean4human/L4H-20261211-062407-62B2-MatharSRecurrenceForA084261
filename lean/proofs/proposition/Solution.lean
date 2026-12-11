import Target
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators

private def Mathar.seed (k : ℕ) : ℤ :=
  if k % 2 = 0 then (Nat.factorial (k / 2) : ℤ) else 0

private theorem Mathar.seed_even (j : ℕ) :
    Mathar.seed (2 * j) = (Nat.factorial j : ℤ) := by
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  simp [Mathar.seed, hmod, hdiv]

private theorem Mathar.seed_odd (j : ℕ) : Mathar.seed (2 * j + 1) = 0 := by
  simp [Mathar.seed]

private theorem Mathar.seed_recurrence (k : ℕ) :
    2 * Mathar.seed (k + 3) + 2 * Mathar.seed (k + 2) - 3 * Mathar.seed (k + 1)
      - 2 * Mathar.seed k = (k : ℤ) * (Mathar.seed (k + 1) + Mathar.seed k) := by
  by_cases he : k % 2 = 0
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 2 * j := ⟨k / 2, by omega⟩
    rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega,
      show 2 * j + 2 = 2 * (j + 1) by omega]
    simp [Mathar.seed_even, Mathar.seed_odd, Nat.factorial_succ]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rw [show 2 * j + 1 + 3 = 2 * (j + 2) by omega,
      show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
    simp [Mathar.seed_even, Mathar.seed_odd, show j + 2 = (j + 1) + 1 by omega,
      Nat.factorial_succ]
    ring

private def Mathar.transform (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * c k

private theorem Mathar.pascal (c : ℕ → ℤ) (n : ℕ) :
    Mathar.transform c (n + 1) = Mathar.transform c n + Mathar.transform (fun k => c (k + 1)) n := by
  simpa [Mathar.transform, Nat.add_assoc] using Finset.sum_choose_succ_mul (fun k _ => c k) n

private theorem Mathar.weighted (c : ℕ → ℤ) (n : ℕ) :
    (n : ℤ) * Mathar.transform (fun k => c (k + 1)) n =
      Mathar.transform (fun k => (k : ℤ) * (c (k + 1) + c k)) n := by
  have hWeightedSucc : Mathar.transform (fun k => (k : ℤ) * c k) (n + 1) =
      (n + 1 : ℤ) * Mathar.transform (fun k => c (k + 1)) n := by
    unfold Mathar.transform
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have h := congrArg (fun a : ℕ => (a : ℤ)) (Nat.add_one_mul_choose_eq n k)
    push_cast at h ⊢
    simpa only [mul_assoc] using congrArg (fun a : ℤ => a * c (k + 1)) h.symm
  rw [Mathar.pascal] at hWeightedSucc
  simp only [Mathar.transform, Nat.cast_add, Nat.cast_one, add_mul, mul_add,
    Finset.sum_add_distrib, one_mul, ← mul_assoc] at hWeightedSucc ⊢
  linarith

private theorem Mathar.transform_seed (n : ℕ) :
    Mathar.transform Mathar.seed n = (matharA n : ℤ) := by
  let f : ℕ → ℤ := fun k => (n.choose k : ℤ) * Mathar.seed k
  have hpair (m : ℕ) : (∑ k ∈ Finset.range (2 * m), f k) =
      ∑ j ∈ Finset.range m, (n.choose (2 * j) : ℤ) * (Nat.factorial j : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ (n := 2 * m), ih, Finset.sum_range_succ]
      simp [f, Mathar.seed_even, Mathar.seed_odd]
  have hbound : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  calc
    Mathar.transform Mathar.seed n = ∑ k ∈ Finset.range (2 * (n / 2 + 1)), f k := by
      apply Finset.sum_subset (Finset.range_mono hbound)
      intro k _ hk
      have hnk : n < k := by simpa using hk
      simp [Nat.choose_eq_zero_of_lt hnk]
    _ = (matharA n : ℤ) := by
      rw [hpair]
      simp [matharA, Nat.cast_sum, Nat.cast_mul]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show ∀ m : ℕ, m + 3 - 1 = m + 2 by omega,
    show ∀ m : ℕ, m + 3 - 2 = m + 1 by omega,
    show ∀ m : ℕ, m + 3 - 3 = m by omega, ← Mathar.transform_seed]
  let T := fun (j n : ℕ) => Mathar.transform (fun k => Mathar.seed (k + j)) n
  have hshift (j n : ℕ) : T j (n + 1) = T j n + T (j + 1) n := by
    simpa [T, Nat.add_left_comm, Nat.add_comm] using
      Mathar.pascal (fun k => Mathar.seed (k + j)) n
  have hsum : 2 * T 3 m + 2 * T 2 m - 3 * T 1 m - 2 * T 0 m = (m : ℤ) * T 1 m := by
    rw [show (m : ℤ) * T 1 m = _ from Mathar.weighted Mathar.seed m]
    simp only [T, Mathar.transform, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Nat.add_zero]
    linear_combination (m.choose k : ℤ) * Mathar.seed_recurrence k
  change 2 * T 0 (m + 3) - 4 * T 0 (m + 2) + (2 - ((m + 3 : ℕ) : ℤ)) * T 0 (m + 1)
    + (((m + 3 : ℕ) : ℤ) - 2) * T 0 m = 0
  rw [hshift 0 (m + 2), hshift 0 (m + 1), hshift 1 (m + 1),
    hshift 0 m, hshift 1 m, hshift 2 m]
  push_cast
  linear_combination hsum
