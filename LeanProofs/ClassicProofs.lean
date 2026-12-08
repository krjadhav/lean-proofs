/-!
# Classic Proofs

Elementary number theory proved from core Lean only (no external
libraries): properties of Fibonacci numbers and Euclid's proof of the
infinitude of primes. Primality, factorial, and least-prime-factor
search are defined here from scratch.
-/

namespace ClassicProofs

/-- Fibonacci numbers. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_add_two (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

theorem fib_pos {n : Nat} (h : 0 < n) : 0 < fib n := by
  cases n with
  | zero => contradiction
  | succ n =>
    cases n with
    | zero => decide
    | succ m =>
      rw [fib_add_two]
      exact Nat.add_pos_left (fib_pos (Nat.zero_lt_succ _)) _

/-- The sum of the first `n` Fibonacci numbers, plus one, is `fib (n+1)`. -/
theorem fib_sum (n : Nat) :
    ((List.range n).map fib).sum + 1 = fib (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    rw [fib_add_two] at *
    omega

/-- Primality: at least 2, with no divisors other than 1 and itself. -/
def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (fact_pos n) (by omega)

theorem dvd_fact {k : Nat} (hk : 0 < k) :
    ∀ {n : Nat}, k ≤ n → k ∣ fact n
  | 0, h => absurd h (by omega)
  | n + 1, h =>
    if hle : k ≤ n then
      Nat.dvd_mul_right_of_dvd (dvd_fact hk hle) (n + 1)
    else by
      have hkeq : k = n + 1 := by omega
      subst hkeq
      exact Nat.dvd_mul_left _ _

/-- Upward search for the first divisor of `n` starting at `k`, with
    `fuel` steps of fuel. Returns `n` if the fuel runs out. -/
def findDivisor (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel + 1, k => if k ∣ n then k else findDivisor n fuel (k + 1)

/-- The search finds a divisor of `n` that is at least 2, and nothing in
    `[2, p)` divides `n`, provided the fuel suffices to reach `n` and the
    interval below the start point was already known divisor-free. -/
theorem findDivisor_spec (n : Nat) (hn : 2 ≤ n) :
    ∀ fuel k, 2 ≤ k → n + 1 ≤ k + fuel →
      (∀ d, 2 ≤ d → d < k → ¬ d ∣ n) →
      2 ≤ findDivisor n fuel k ∧
      findDivisor n fuel k ∣ n ∧
      (∀ d, 2 ≤ d → d < findDivisor n fuel k → ¬ d ∣ n)
  | 0, k, _, hfuel, hinv => by
      refine ⟨hn, Nat.dvd_refl n, fun d hd2 hdlt hdvd => ?_⟩
      have hdlt' : d < n := hdlt
      exact hinv d hd2 (by omega) hdvd
  | fuel + 1, k, hk2, hfuel, hinv => by
      simp only [findDivisor]
      split
      · rename_i hdvd
        exact ⟨hk2, hdvd, hinv⟩
      · rename_i hdvd
        exact findDivisor_spec n hn fuel (k + 1) (by omega) (by omega)
          (fun d hd2 hdlt => by
            rcases Nat.lt_or_ge d k with h | h
            · exact hinv d hd2 h
            · have : d = k := by omega
              subst this
              exact hdvd)

/-- The least divisor of `n` that is at least 2. -/
def leastFactor (n : Nat) : Nat := findDivisor n n 2

theorem leastFactor_spec (n : Nat) (hn : 2 ≤ n) :
    2 ≤ leastFactor n ∧
    leastFactor n ∣ n ∧
    (∀ d, 2 ≤ d → d < leastFactor n → ¬ d ∣ n) :=
  findDivisor_spec n hn n 2 (by omega) (by omega) (fun d hd2 hdlt => by omega)

/-- Every `n ≥ 2` has a prime factor: the least divisor at least 2 is prime. -/
theorem exists_prime_factor (n : Nat) (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  obtain ⟨hp2, hpdvd, hpmin⟩ := leastFactor_spec n hn
  refine ⟨leastFactor n, ⟨hp2, fun m hmp => ?_⟩, hpdvd⟩
  have h0 : 0 < leastFactor n := by omega
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- m < 2 and m ∣ p: m is 0 or 1; m = 0 would force p = 0
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · obtain ⟨c, hc⟩ := hmp
      simp at hc
      omega
    · exact Or.inl rfl
  · -- 2 ≤ m and m ∣ p ∣ n, and m ≤ p; minimality forces m = p
    have hmn : m ∣ n := Nat.dvd_trans hmp hpdvd
    have hmle : m ≤ leastFactor n := Nat.le_of_dvd h0 hmp
    have : ¬ m < leastFactor n := fun hlt => hpmin m hm hlt hmn
    exact Or.inr (by omega)

/-- Euclid: for every `n` there is a prime strictly larger than `n`. -/
theorem infinitude_of_primes (n : Nat) : ∃ p, n < p ∧ Prime p := by
  have hN : 2 ≤ fact n + 1 := by have := fact_pos n; omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := exists_prime_factor (fact n + 1) hN
  refine ⟨p, ?_, hp_prime⟩
  rcases Nat.lt_or_ge n p with h | h
  · exact h
  · exfalso
    -- p ≤ n, so p divides n! and hence divides (n! + 1) - n! = 1
    have hdvd_fact : p ∣ fact n := dvd_fact (by have := hp_prime.1; omega) h
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd_fact).mp hp_dvd
    have hple : p ≤ 1 := Nat.le_of_dvd (by decide) hdvd_one
    have := hp_prime.1
    omega

end ClassicProofs
