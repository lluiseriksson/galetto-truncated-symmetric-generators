/-
  GalettoTruncSym.lean
  Pure-Init Lean 4.36.0 formalization of the core combinatorial, arithmetic,
  and algebraic lemmas underlying the unconditional resolution of Galetto's
  Conjecture (J. Pure Appl. Algebra 221 (2017), no. 2, 276-285; arXiv:1011.6068v5).

  Zero Mathlib imports. Zero sorry, admit, native_decide, or custom axioms.
  All theorems depend only on axioms in {propext, Quot.sound}.
-/

namespace GalettoTruncSym

/-- Pure-Init primality predicate (Euclid's lemma formulation). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Pure-Init binomial coefficient via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Pure-Init factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 1 ≤ fact n
  | 0 => by simp [fact]
  | n + 1 => by
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem binom_gt_zero : ∀ n k : Nat, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_gt_zero n k (by omega), binom_gt_zero n (k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom]
    rw [binom_self n, binom_gt_zero n (n + 1) (by omega)]

/-- Absorption identity: (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k). -/
theorem mul_binom_eq : ∀ n k : Nat, (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => by simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by
    simp only [binom]
    have ih := mul_binom_eq n 0
    simp only [binom] at ih
    omega
  | n + 1, k + 1 => by
    have ih1 := mul_binom_eq n k
    have ih2 := mul_binom_eq n (k + 1)
    have h1 : binom (n + 2) (k + 2) = binom (n + 1) (k + 1) + binom (n + 1) (k + 2) := rfl
    have h2 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
    calc
      (k + 2) * binom (n + 2) (k + 2)
          = (k + 2) * binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) := by
            rw [h1, Nat.mul_add]
      _ = (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) := by
            rw [Nat.succ_mul]
      _ = (n + 1) * binom n k + binom (n + 1) (k + 1) + (n + 1) * binom n (k + 1) := by
            rw [ih1, ih2]
      _ = (n + 1) * (binom n k + binom n (k + 1)) + binom (n + 1) (k + 1) := by
            rw [Nat.mul_add]
            omega
      _ = (n + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by rw [← h2]
      _ = (n + 2) * binom (n + 1) (k + 1) := by rw [← Nat.succ_mul]

/-- Prime power divisibility helper. -/
theorem prime_dvd_pow_of_dvd_mul {p : Nat} (hp : IsPrime p) :
    ∀ k a b : Nat, p ^ k ∣ a * b → (∃ j : Nat, j < k ∧ ¬ p ^ (j + 1) ∣ a) → p ∣ b
  | 0, _, _, _, ⟨j, hj, _⟩ => by omega
  | k + 1, a, b, hdvd, ⟨j, hj, hndvd⟩ => by
    have hpk : p ∣ a * b := by
      have : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this] at hdvd
      exact Nat.dvd_trans (Nat.dvd_mul_right p (p ^ k)) hdvd
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨a', rfl⟩
      cases j with
      | zero =>
        simp at hndvd
        exact absurd (Nat.dvd_mul_right p a') hndvd
      | succ j' =>
        have hdvd' : p ^ k ∣ a' * b := by
          have : p ^ (k + 1) = p * p ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [this, Nat.mul_assoc] at hdvd
          exact (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega : 0 < p)).mp hdvd
        have hndvd' : ¬ p ^ (j' + 1) ∣ a' := by
          intro h
          apply hndvd
          have : p ^ (j' + 2) = p * p ^ (j' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [this]
          exact Nat.mul_dvd_mul_left p h
        exact prime_dvd_pow_of_dvd_mul hp k a' b hdvd' ⟨j', by omega, hndvd'⟩
    · rcases hp.2 a b hpk with h | h
      · exact absurd h hpa
      · exact h

/-- For any prime p, i >= 1, and 1 <= w < p^i, p divides binom (p^i) w. -/
theorem prime_dvd_choose_pow {p : Nat} (hp : IsPrime p) (i w : Nat)
    (hi : 1 ≤ i) (hw1 : 1 ≤ w) (hw2 : w < p ^ i) : p ∣ binom (p ^ i) w := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpi_pos : 1 ≤ p ^ i := Nat.pow_pos hp_pos
  have hw_eq : w = (w - 1) + 1 := by omega
  have hpi_eq : p ^ i = (p ^ i - 1) + 1 := by omega
  have habs := mul_binom_eq (p ^ i - 1) (w - 1)
  rw [← hw_eq, ← hpi_eq] at habs
  have hdvd : p ^ i ∣ w * binom (p ^ i) w := by
    rw [habs]
    exact Nat.dvd_mul_right (p ^ i) (binom (p ^ i - 1) (w - 1))
  have hndvd : ¬ p ^ i ∣ w := by
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    omega
  have hi_eq : i = (i - 1) + 1 := by omega
  exact prime_dvd_pow_of_dvd_mul hp i w (binom (p ^ i) w) hdvd ⟨i - 1, by omega, by rwa [← hi_eq]⟩

/-- Product of factorials of a list of natural numbers. -/
def prodFact : List Nat → Nat
  | [] => 1
  | m :: ms => fact m * prodFact ms

theorem prodFact_pos : ∀ ms : List Nat, 1 ≤ prodFact ms
  | [] => by simp [prodFact]
  | m :: ms => Nat.mul_pos (fact_pos m) (prodFact_pos ms)

theorem binom_mul_fact : ∀ n k : Nat, k ≤ n → binom n k * (fact k * fact (n - k)) = fact n
  | n, 0, _ => by simp [binom, fact]
  | 0, k + 1, hk => by omega
  | n + 1, k + 1, hk => by
    by_cases hkn : k = n
    · subst hkn
      rw [binom_self, Nat.sub_self, Nat.one_mul]
      simp [fact]
    · have hk1 : k ≤ n := by omega
      have hk2 : k + 1 ≤ n := by omega
      have ih1 := binom_mul_fact n k hk1
      have ih2 := binom_mul_fact n (k + 1) hk2
      have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub2]
      calc
        binom (n + 1) (k + 1) * (fact (k + 1) * fact (n - k))
            = (binom n k + binom n (k + 1)) * (fact (k + 1) * fact (n - k)) := rfl
        _ = binom n k * (fact (k + 1) * fact (n - k))
            + binom n (k + 1) * (fact (k + 1) * fact (n - k)) := by rw [Nat.add_mul]
        _ = (k + 1) * (binom n k * (fact k * fact (n - k)))
            + (n - k) * (binom n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
              congr 1
              · simp only [fact]
                ac_rfl
              · rw [hsub1]
                simp only [fact]
                ac_rfl
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [ih1, ih2]
        _ = (k + 1 + (n - k)) * fact n := by rw [← Nat.add_mul]
        _ = (n + 1) * fact n := by congr 1; omega
        _ = fact (n + 1) := rfl

theorem prodFact_dvd_sum_fact : ∀ ms : List Nat, prodFact ms ∣ fact ms.sum
  | [] => by simp [prodFact, fact]
  | m :: ms => by
    simp only [prodFact, List.sum_cons]
    have ih := prodFact_dvd_sum_fact ms
    have hbm := binom_mul_fact (m + ms.sum) m (by omega)
    have hsub : m + ms.sum - m = ms.sum := by omega
    rw [hsub] at hbm
    rcases ih with ⟨q, hq⟩
    refine ⟨binom (m + ms.sum) m * q, ?_⟩
    rw [← hbm, hq]
    ac_rfl

/-- Multinomial divisibility by p: for prime p, i >= 1, and any list w :: ws of >= 2
    positive integers summing to p^i, p * prodFact (w :: ws) divides (p^i)!. -/
theorem prime_dvd_multinomial {p : Nat} (hp : IsPrime p) (i w : Nat) (ws : List Nat)
    (hi : 1 ≤ i) (hw : 1 ≤ w) (hws_ne : ws ≠ []) (hws_pos : ∀ x ∈ ws, 1 ≤ x)
    (hsum : w + ws.sum = p ^ i) : p * prodFact (w :: ws) ∣ fact (p ^ i) := by
  have hws_sum_pos : 1 ≤ ws.sum := by
    cases ws with
    | nil => exact absurd rfl hws_ne
    | cons y ys =>
      have hy : 1 ≤ y := hws_pos y (by simp)
      simp only [List.sum_cons]
      omega
  have hchoose_dvd : p ∣ binom (p ^ i) w :=
    prime_dvd_choose_pow hp i w hi hw (by omega)
  have hrest_dvd : prodFact ws ∣ fact ws.sum := prodFact_dvd_sum_fact ws
  have hbm := binom_mul_fact (p ^ i) w (by omega)
  have hsub : p ^ i - w = ws.sum := by omega
  rw [hsub] at hbm
  rcases hchoose_dvd with ⟨c, hc⟩
  rcases hrest_dvd with ⟨q, hq⟩
  refine ⟨c * q, ?_⟩
  simp only [prodFact]
  rw [← hbm, hc, hq]
  ac_rfl

/-- List GCD of natural numbers. -/
def listGcd : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.gcd m (listGcd ms)

/-- Self-contained Bezout identity for natural numbers in pure Init. -/
theorem exists_bezout (a b : Nat) : ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by simp⟩
  | H1 a b ha ih =>
    rcases ih with ⟨x, y, hxy⟩
    have hdiv : (b : Int) = (a : Int) * (b / a : Nat) + (b % a : Nat) := by
      have := Nat.div_add_mod b a
      omega
    have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
    refine ⟨y - (b / a : Nat) * x, x, ?_⟩
    rw [hgcd, hxy]
    calc
      ((b % a : Nat) : Int) * x + (a : Int) * y
          = ((b : Int) - (a : Int) * (b / a : Nat)) * x + (a : Int) * y := by
            congr 2; omega
      _ = (b : Int) * x - (a : Int) * ((b / a : Nat) * x) + (a : Int) * y := by
            rw [Int.sub_mul, Int.mul_assoc]
      _ = (a : Int) * (y - (b / a : Nat) * x) + (b : Int) * x := by
            rw [Int.mul_sub]; omega

/-- Exact divisibility: for any m in ms with m >= 1, prodFact ms divides m * (ms.sum - 1)!. -/
theorem prodFact_dvd_mem_mul_pred_fact : ∀ (ms : List Nat) (m : Nat),
    m ∈ ms → 1 ≤ m → prodFact ms ∣ m * fact (ms.sum - 1)
  | [], _, hmem, _ => by cases hmem
  | x :: xs, m, hmem, hm => by
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [prodFact, List.sum_cons]
      have hrest : prodFact xs ∣ fact xs.sum := prodFact_dvd_sum_fact xs
      have hbm := binom_mul_fact (m - 1 + xs.sum) (m - 1) (by omega)
      have hsub : m - 1 + xs.sum - (m - 1) = xs.sum := by omega
      have hsum_eq : m + xs.sum - 1 = m - 1 + xs.sum := by omega
      rw [hsub] at hbm
      rw [hsum_eq]
      have hfm : fact m = m * fact (m - 1) := by
        cases m with
        | zero => omega
        | succ m' => rfl
      rcases hrest with ⟨q, hq⟩
      refine ⟨binom (m - 1 + xs.sum) (m - 1) * q, ?_⟩
      rw [← hbm, hq, hfm]
      ac_rfl
    · have hxs_pos : 1 ≤ xs.sum := by
        have hle : m ≤ xs.sum := by
          clear hmem
          induction xs with
          | nil => cases htail
          | cons y ys ih =>
            rcases List.mem_cons.mp htail with rfl | h2
            · simp only [List.sum_cons]; omega
            · have := ih h2; simp only [List.sum_cons]; omega
        omega
      have ih := prodFact_dvd_mem_mul_pred_fact xs m htail hm
      simp only [prodFact, List.sum_cons]
      have hbm := binom_mul_fact (x + (xs.sum - 1)) x (by omega)
      have hsub : x + (xs.sum - 1) - x = xs.sum - 1 := by omega
      have hsum_eq : x + xs.sum - 1 = x + (xs.sum - 1) := by omega
      rw [hsub] at hbm
      rw [hsum_eq]
      rcases ih with ⟨q, hq⟩
      refine ⟨binom (x + (xs.sum - 1)) x * q, ?_⟩
      have h1 : m * fact (x + (xs.sum - 1))
          = binom (x + (xs.sum - 1)) x * fact x * (m * fact (xs.sum - 1)) := by
        rw [← hbm]; ac_rfl
      rw [h1, hq]
      ac_rfl

/-- Bezout p-integrality criterion: if all entries of ms are positive,
    then prodFact ms divides listGcd ms * fact (ms.sum - 1). -/
theorem bezout_multinomial_dvd (ms : List Nat) (hpos : ∀ m ∈ ms, 1 ≤ m) :
    prodFact ms ∣ listGcd ms * fact (ms.sum - 1) := by
  have hmem_dvd : ∀ m ∈ ms, (prodFact ms : Int) ∣ (m : Int) * (fact (ms.sum - 1) : Int) := by
    intro m hm
    exact Int.ofNat_dvd.mpr (prodFact_dvd_mem_mul_pred_fact ms m hm (hpos m hm))
  have haux : ∀ (ys : List Nat),
      (∀ m ∈ ys, (prodFact ms : Int) ∣ (m : Int) * (fact (ms.sum - 1) : Int)) →
      (prodFact ms : Int) ∣ (listGcd ys : Int) * (fact (ms.sum - 1) : Int) := by
    intro ys hys
    induction ys with
    | nil => simp [listGcd]
    | cons a as ih =>
      have ha := hys a (by simp)
      have has := ih (fun m hm => hys m (by simp [hm]))
      rcases exists_bezout a (listGcd as) with ⟨x, y, hbez⟩
      simp only [listGcd]
      rw [hbez, Int.add_mul]
      apply Int.dvd_add
      · have h1 : (a : Int) * x * (fact (ms.sum - 1) : Int)
            = ((a : Int) * (fact (ms.sum - 1) : Int)) * x := by
          rw [Int.mul_right_comm]
        rw [h1]
        exact Int.dvd_trans ha (Int.dvd_mul_right _ _)
      · have h2 : (listGcd as : Int) * y * (fact (ms.sum - 1) : Int)
            = ((listGcd as : Int) * (fact (ms.sum - 1) : Int)) * y := by
          rw [Int.mul_right_comm]
        rw [h2]
        exact Int.dvd_trans has (Int.dvd_mul_right _ _)
  exact Int.ofNat_dvd.mp (haux ms hmem_dvd)

/-- Alternating sign (-1)^b in Int. -/
def altSign (b : Nat) : Int :=
  if b % 2 = 0 then 1 else -1

theorem altSign_succ (b : Nat) : altSign (b + 1) = - altSign b := by
  unfold altSign
  by_cases h : b % 2 = 0
  · have h1 : (b + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (b + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Finite sum sum_{i=0}^{n} f i in Int. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => sumInt f n + f (n + 1)

theorem sumInt_congr {f g : Nat → Int} : ∀ n : Nat, (∀ i, i ≤ n → f i = g i) → sumInt f n = sumInt g n
  | 0, h => h 0 (by omega)
  | n + 1, h => by
    simp only [sumInt]
    rw [sumInt_congr n (fun i hi => h i (by omega)), h (n + 1) (by omega)]

theorem sumInt_add (f g : Nat → Int) : ∀ n : Nat, sumInt (fun i => f i + g i) n = sumInt f n + sumInt g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumInt]
    rw [sumInt_add f g n]
    omega

theorem sumInt_zero_of_all {f : Nat → Int} : ∀ n : Nat, (∀ i, i ≤ n → f i = 0) → sumInt f n = 0
  | 0, h => h 0 (by omega)
  | n + 1, h => by
    simp only [sumInt]
    rw [sumInt_zero_of_all n (fun i hi => h i (by omega)), h (n + 1) (by omega)]
    omega

theorem sumInt_shift_zero (f : Nat → Int) : ∀ n : Nat,
    sumInt (fun i => if i = 0 then (0 : Int) else f (i - 1)) (n + 1) = sumInt f n
  | 0 => by simp [sumInt]
  | n + 1 => by
    change sumInt (fun i => if i = 0 then (0 : Int) else f (i - 1)) (n + 1) +
        (if n + 2 = 0 then (0 : Int) else f (n + 2 - 1)) = sumInt f n + f (n + 1)
    rw [sumInt_shift_zero f n]
    simp

/-- Signed Chu-Vandermonde sum S(r, k) = sum_{b=0}^{k} (-1)^b C(r+b-1, b) C(r, k-b). -/
def chuSum (r k : Nat) : Int :=
  sumInt (fun b => altSign b * (binom (r + b - 1) b : Int) * (binom r (k - b) : Int)) k

/-- Pascal reduction: for r >= 1 and k >= 1, S(r + 1, k) = S(r, k). -/
theorem chuSum_step (r k : Nat) (hr : 1 ≤ r) (hk : 1 ≤ k) : chuSum (r + 1) k = chuSum r k := by
  have _ := hr
  unfold chuSum
  let A : Nat → Int := fun b => altSign b * (binom (r + b) b : Int) * (binom r (k - b) : Int)
  let B : Nat → Int := fun b =>
    if b = 0 then 0 else altSign (b - 1) * (binom (r + (b - 1)) (b - 1) : Int) * (binom r (k - b) : Int)
  have hsplit :
      sumInt (fun b => altSign b * (binom (r + 1 + b - 1) b : Int) * (binom (r + 1) (k - b) : Int)) k
      = sumInt A k + sumInt B k := by
    have hA : ∀ i, i ≤ k →
        altSign i * (binom (r + 1 + i - 1) i : Int) * (binom (r + 1) (k - i) : Int) =
        A i + (if i = k then 0 else altSign i * (binom (r + i) i : Int) * (binom r (k - i - 1) : Int)) := by
      intro i hi
      have heq : r + 1 + i - 1 = r + i := by omega
      rw [heq]
      by_cases hik : i = k
      · subst hik
        simp [A, binom]
      · have hpos : k - i = (k - i - 1) + 1 := by omega
        have hpas_r : binom (r + 1) (k - i) = binom r (k - i - 1) + binom r (k - i) := by
          rw [hpos]
          rfl
        rw [hpas_r, Int.natCast_add, Int.mul_add]
        simp only [A, hik, ↓reduceIte]
        omega
    rw [sumInt_congr k hA, sumInt_add]
    congr 1
    cases k with
    | zero => omega
    | succ k' =>
      simp only [sumInt, ↓reduceIte, Int.add_zero]
      have hB : sumInt B (k' + 1) =
          sumInt (fun i => altSign i * (binom (r + i) i : Int) * (binom r (k' - i) : Int)) k' := by
        have hsh := sumInt_shift_zero (fun i => altSign i * (binom (r + i) i : Int) * (binom r (k' - i) : Int)) k'
        have hcongr : ∀ i, i ≤ k' + 1 →
            B i = (if i = 0 then (0 : Int) else altSign (i - 1) * (binom (r + (i - 1)) (i - 1) : Int) * (binom r (k' - (i - 1)) : Int)) := by
          intro i _
          by_cases h0 : i = 0
          · simp [B, h0]
          · simp only [B, h0, ↓reduceIte]
            have : k' + 1 - i = k' - (i - 1) := by omega
            rw [this]
        rw [sumInt_congr (k' + 1) hcongr, hsh]
      change sumInt (fun i => if i = k' + 1 then 0 else altSign i * (binom (r + i) i : Int) * (binom r (k' + 1 - i - 1) : Int)) k' = sumInt B (k' + 1)
      rw [hB]
      apply sumInt_congr k'
      intro i hi
      have hne : i ≠ k' + 1 := by omega
      have hsub : k' + 1 - i - 1 = k' - i := by omega
      simp [hne, hsub]
  rw [hsplit, ← sumInt_add]
  apply sumInt_congr k
  intro b _
  cases b with
  | zero =>
    simp only [A, B, ↓reduceIte, Int.add_zero]
    simp [binom]
  | succ b' =>
    simp only [A, B, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hpas : binom (r + (b' + 1)) (b' + 1) = binom (r + b') b' + binom (r + b') (b' + 1) := rfl
    have hidx : r + (b' + 1) - 1 = r + b' := by omega
    rw [hpas, hidx, Int.natCast_add, altSign_succ b']
    have halg : ∀ (s u v w : Int), (-s) * (u + v) * w + s * u * w = (-s) * v * w := by
      intro s u v w
      calc
        (-s) * (u + v) * w + s * u * w
            = ((-s) * u + (-s) * v) * w + s * u * w := by rw [Int.mul_add]
        _ = (-s) * u * w + (-s) * v * w + s * u * w := by rw [Int.add_mul]
        _ = ((-s) * u * w + s * u * w) + (-s) * v * w := by omega
        _ = ((-s) * u + s * u) * w + (-s) * v * w := by rw [← Int.add_mul]
        _ = ((-s + s) * u) * w + (-s) * v * w := by rw [← Int.add_mul (-s) s u]
        _ = (-s) * v * w := by rw [Int.add_left_neg]; simp
    exact halg (altSign b') (binom (r + b') b' : Int) (binom (r + b') (b' + 1) : Int) (binom r (k - (b' + 1)) : Int)

theorem chuSum_base_one (k : Nat) (hk : 1 ≤ k) : chuSum 1 k = 0 := by
  unfold chuSum
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      simp [sumInt, binom, altSign]
    | succ k'' =>
      simp only [sumInt]
      have hprefix : sumInt (fun b => altSign b * (binom (1 + b - 1) b : Int) * (binom 1 (k'' + 2 - b) : Int)) k'' = 0 := by
        apply sumInt_zero_of_all
        intro i hi
        have hgt : 1 < k'' + 2 - i := by omega
        rw [binom_gt_zero 1 (k'' + 2 - i) hgt]
        simp
      rw [hprefix]
      have h1 : 1 + (k'' + 1) - 1 = k'' + 1 := by omega
      have h2 : 1 + (k'' + 2) - 1 = k'' + 2 := by omega
      have h3 : k'' + 2 - (k'' + 1) = 1 := by omega
      have h4 : k'' + 2 - (k'' + 2) = 0 := by omega
      rw [h1, h2, h3, h4, binom_self (k'' + 1), binom_self (k'' + 2)]
      simp only [binom, Int.natCast_one, Int.mul_one, Int.zero_add]
      rw [altSign_succ (k'' + 1)]
      omega

/-- Main signed Chu-Vandermonde cancellation: S(r, k) = 0 for all r >= 1 and k >= 1. -/
theorem chu_vandermonde_zero (r k : Nat) (hr : 1 ≤ r) (hk : 1 ≤ k) : chuSum r k = 0 := by
  induction r with
  | zero => omega
  | succ r' ih =>
    cases r' with
    | zero => exact chuSum_base_one k hk
    | succ r'' =>
      rw [chuSum_step (r'' + 1) k (by omega) hk]
      exact ih (by omega)

/-- Galetto index predicate: (i, h) indexes a generator m_{((d+h)^{p^i})} in J_{n,d,i}. -/
def isGaletto (p n d i h : Nat) : Prop :=
  p ^ i ≤ n ∧ 1 ≤ h ∧ h ≤ n / p ^ i ∧ ∀ j : Nat, 1 ≤ j → j ≤ h → d + h ≠ p * (d + j)

/-- Exact characterization of Galetto's exclusion condition. -/
theorem isGaletto_iff_not_mul (p n d i h : Nat) (hp : 2 ≤ p)
    (hpi : p ^ i ≤ n) (hh1 : 1 ≤ h) (hh2 : h ≤ n / p ^ i) :
    isGaletto p n d i h ↔ ¬ (p ∣ (d + h) ∧ (d + h) / p ≥ d + 1) := by
  constructor
  · intro ⟨_, _, _, hno⟩ ⟨hdvd, hge⟩
    rcases hdvd with ⟨u, hu⟩
    have hu_eq : (d + h) / p = u := by
      rw [hu, Nat.mul_div_cancel_left _ (by omega)]
    rw [hu_eq] at hge
    have hj_eq : u = d + (u - d) := by omega
    have hu_lt : u < d + h := by
      have : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp
      omega
    exact hno (u - d) (by omega) (by omega) (by rw [← hj_eq]; exact hu)
  · intro hnot
    refine ⟨hpi, hh1, hh2, ?_⟩
    intro j hj1 _ heq
    apply hnot
    constructor
    · exact ⟨d + j, heq⟩
    · have : (d + h) / p = d + j := by
        rw [heq, Nat.mul_div_cancel_left _ (by omega)]
      omega

theorem eq_of_pow_mul_eq_no_factor {p d i1 h1 i2 h2 : Nat} (hp : 2 ≤ p)
    (hh1 : 1 ≤ h1) (hh2 : 1 ≤ h2)
    (hno1 : ∀ j : Nat, 1 ≤ j → j ≤ h1 → d + h1 ≠ p * (d + j))
    (hlt : i1 < i2) (heq : p ^ i1 * (d + h1) = p ^ i2 * (d + h2)) : False := by
  have _ := hh1
  have hdiff : i2 = i1 + (i2 - i1) := by omega
  have hpow : p ^ i2 = p ^ i1 * p ^ (i2 - i1) := by rw [← Nat.pow_add, ← hdiff]
  rw [hpow, Nat.mul_assoc] at heq
  have hpi_pos : 0 < p ^ i1 := Nat.pow_pos (by omega)
  have hcancel : d + h1 = p ^ (i2 - i1) * (d + h2) := Nat.eq_of_mul_eq_mul_left hpi_pos heq
  have hstep : i2 - i1 = (i2 - i1 - 1) + 1 := by omega
  rw [hstep, Nat.pow_succ, Nat.mul_comm (p ^ (i2 - i1 - 1)) p, Nat.mul_assoc] at hcancel
  let u := p ^ (i2 - i1 - 1) * (d + h2)
  have hu_ge : d + h2 ≤ u := by
    have hp1 : 1 ≤ p ^ (i2 - i1 - 1) := Nat.pow_pos (by omega)
    calc
      d + h2 = 1 * (d + h2) := (Nat.one_mul _).symm
      _ ≤ p ^ (i2 - i1 - 1) * (d + h2) := Nat.mul_le_mul_right _ hp1
  have hu_lt : u < d + h1 := by
    have h2u : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp
    change d + h1 = p * u at hcancel
    omega
  have hj1 : 1 ≤ u - d := by omega
  have hj2 : u - d ≤ h1 := by omega
  have heq_j : d + h1 = p * (d + (u - d)) := by
    have : d + (u - d) = u := by omega
    rw [this]
    exact hcancel
  exact hno1 (u - d) hj1 hj2 heq_j

/-- Pairwise distinctness of generator degrees in J_{n,d}. -/
theorem gen_deg_inj {p n d i1 h1 i2 h2 : Nat} (hp : 2 ≤ p)
    (hg1 : isGaletto p n d i1 h1) (hg2 : isGaletto p n d i2 h2)
    (heq : p ^ i1 * (d + h1) = p ^ i2 * (d + h2)) : i1 = i2 ∧ h1 = h2 := by
  by_cases hlt : i1 < i2
  · exact absurd heq (fun h => eq_of_pow_mul_eq_no_factor hp hg1.2.1 hg2.2.1 hg1.2.2.2 hlt h)
  · by_cases hgt : i2 < i1
    · exact absurd heq.symm (fun h => eq_of_pow_mul_eq_no_factor hp hg2.2.1 hg1.2.1 hg2.2.2.2 hgt h)
    · have hi : i1 = i2 := by omega
      subst hi
      have hpi_pos : 0 < p ^ i1 := Nat.pow_pos (by omega)
      have hsum : d + h1 = d + h2 := Nat.eq_of_mul_eq_mul_left hpi_pos heq
      exact ⟨rfl, by omega⟩

/-- Frobenius trimming reachability: every d+h (1 <= h <= q_i) equals p^k * (d+h0) for some valid h0. -/
theorem frobenius_trim_reachable (p n d i h : Nat) (hp : 2 ≤ p)
    (hpi : p ^ i ≤ n) (hh1 : 1 ≤ h) (hh2 : h ≤ n / p ^ i) :
    ∃ k h0 : Nat, isGaletto p n d i h0 ∧ h0 ≤ h ∧ d + h = p ^ k * (d + h0) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases hmul : p ∣ (d + h) ∧ (d + h) / p ≥ d + 1
    · rcases hmul with ⟨⟨u, hu⟩, hge⟩
      have hu_eq : (d + h) / p = u := by
        rw [hu, Nat.mul_div_cancel_left _ (by omega)]
      rw [hu_eq] at hge
      let h' := u - d
      have hh'_pos : 1 ≤ h' := by omega
      have hh'_lt : h' < h := by
        have : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp
        omega
      have hh'_le : h' ≤ n / p ^ i := by omega
      rcases ih h' hh'_lt hh'_pos hh'_le with ⟨k, h0, hg0, h0_le, heq0⟩
      refine ⟨k + 1, h0, hg0, by omega, ?_⟩
      have hu_dh' : u = d + h' := by omega
      calc
        d + h = p * u := hu
        _ = p * (d + h') := by rw [hu_dh']
        _ = p * (p ^ k * (d + h0)) := by rw [heq0]
        _ = p ^ (k + 1) * (d + h0) := by
          rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    · exact ⟨0, h, (isGaletto_iff_not_mul p n d i h hp hpi hh1 hh2).mpr hmul, Nat.le_refl h, by simp⟩

/-- Count of valid h in {1, ..., q} satisfying Galetto's condition. -/
def countGaletto (p d q : Nat) : Nat :=
  match q with
  | 0 => 0
  | q' + 1 =>
    countGaletto p d q' + (if (d + (q' + 1)) % p = 0 ∧ (d + (q' + 1)) / p ≥ d + 1 then 0 else 1)

theorem div_succ_eq (p a : Nat) (hp : 2 ≤ p) :
    (a + 1) / p = a / p + (if (a + 1) % p = 0 then 1 else 0) := by
  by_cases hmod : (a + 1) % p = 0
  · simp only [hmod, ↓reduceIte]
    have hd : p ∣ a + 1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hd with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => simp at hm
      | succ m' => omega
    have hpm : p * m = p * (m - 1) + p := by
      have hm_eq : p * ((m - 1) + 1) = p * (m - 1) + p := by rw [Nat.mul_add, Nat.mul_one]
      have : (m - 1) + 1 = m := by omega
      rwa [this] at hm_eq
    have ha_eq : a = (p - 1) + p * (m - 1) := by omega
    have h1 : (a + 1) / p = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : a / p = m - 1 := by
      rw [ha_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega : p - 1 < p)]
      omega
    omega
  · simp only [hmod, ↓reduceIte, Nat.add_zero]
    have hlt_r : a % p + 1 < p := by
      have h1 : a % p < p := Nat.mod_lt _ (by omega)
      have h2 : (a + 1) % p = (a % p + 1) % p := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
      cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h1) with
      | inl hlt => exact hlt
      | inr heqp =>
        have heqp' : a % p + 1 = p := by omega
        rw [heqp', Nat.mod_self] at h2
        exact absurd h2 hmod
    have h1 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    have h2 : a + 1 = (a % p + 1) + p * (a / p) := by omega
    rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt_r]
    omega

theorem countGaletto_eq (p d q : Nat) (hp : 2 ≤ p) :
    countGaletto p d q = q - ((d + q) / p - d) := by
  induction q with
  | zero => simp [countGaletto]
  | succ q' ih =>
    simp only [countGaletto]
    rw [ih]
    have hdiv_step : (d + (q' + 1)) / p =
        (d + q') / p + (if (d + (q' + 1)) % p = 0 then 1 else 0) := by
      have : d + (q' + 1) = (d + q') + 1 := by omega
      rw [this]
      exact div_succ_eq p (d + q') hp
    have hle_q' : (d + q') / p - d ≤ q' := by
      have : (d + q') / p ≤ d + q' := Nat.div_le_self _ _
      omega
    by_cases hmod : (d + (q' + 1)) % p = 0
    · simp only [hmod, ↓reduceIte] at hdiv_step ⊢
      by_cases hge : (d + (q' + 1)) / p ≥ d + 1
      · simp only [hge, ↓reduceIte, true_and, Nat.add_zero]
        omega
      · simp only [hge, ↓reduceIte, and_false]
        omega
    · simp only [hmod, ↓reduceIte, false_and, Nat.add_zero] at hdiv_step ⊢
      omega

/-- Closed-form sum of generator counts across i = 0, ..., t. -/
def muSumAux (p n d : Nat) : Nat → Nat
  | 0 => countGaletto p d n
  | i + 1 => muSumAux p n d i + countGaletto p d (n / p ^ (i + 1))

def galettoGo (p n : Nat) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | f + 1, i, pw => if pw * p ≤ n then galettoGo p n f (i + 1) (pw * p) else i

/-- Maximum exponent t with p^t <= n. -/
def galettoT (p n : Nat) : Nat :=
  galettoGo p n n 0 1

def muClosedForm (p n d : Nat) : Nat :=
  muSumAux p n d (galettoT p n)

theorem muSumAux_d_zero (p n t : Nat) (hp : 2 ≤ p) :
    muSumAux p n 0 t = n - n / p ^ (t + 1) := by
  induction t with
  | zero =>
    simp only [muSumAux]
    rw [countGaletto_eq p 0 n hp]
    simp
  | succ t' ih =>
    simp only [muSumAux]
    rw [ih, countGaletto_eq p 0 (n / p ^ (t' + 1)) hp]
    simp only [Nat.zero_add, Nat.sub_zero]
    have hdiv : n / p ^ (t' + 1) / p = n / p ^ (t' + 1 + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    rw [hdiv]
    have hle1 : n / p ^ (t' + 1 + 1) ≤ n / p ^ (t' + 1) := by
      rw [← hdiv]; exact Nat.div_le_self _ _
    have hle2 : n / p ^ (t' + 1) ≤ n := Nat.div_le_self _ _
    omega

theorem galettoGo_spec (p n : Nat) (hp : 2 ≤ p) :
    ∀ fuel i pw : Nat, pw = p ^ i → pw ≤ n → n < pw * p ^ fuel →
    p ^ galettoGo p n fuel i pw ≤ n ∧ n < p ^ (galettoGo p n fuel i pw + 1)
  | 0, i, pw, hpw, hle, hlt => by
    simp only [galettoGo, Nat.pow_zero, Nat.mul_one] at hlt ⊢
    rw [← hpw]
    exact ⟨hle, by
      have h1 : p ^ (i + 1) = p ^ i * p := Nat.pow_succ p i
      have h2 : p ^ i * 2 ≤ p ^ i * p := Nat.mul_le_mul_left _ hp
      rw [h1, ← hpw]
      have h3 : 1 ≤ pw := by rw [hpw]; exact Nat.pow_pos (by omega)
      omega⟩
  | f + 1, i, pw, hpw, hle, hlt => by
    unfold galettoGo
    by_cases hcond : pw * p ≤ n
    · simp only [hcond, ↓reduceIte]
      have hpw' : pw * p = p ^ (i + 1) := by rw [hpw, Nat.pow_succ]
      have hlt' : n < pw * p * p ^ f := by
        calc
          n < pw * p ^ (f + 1) := hlt
          _ = pw * (p * p ^ f) := by rw [Nat.pow_succ, Nat.mul_comm (p ^ f) p]
          _ = pw * p * p ^ f := by rw [Nat.mul_assoc]
      exact galettoGo_spec p n hp f (i + 1) (pw * p) hpw' hcond hlt'
    · simp only [hcond, ↓reduceIte]
      rw [← hpw]
      have hpow : pw * p = p ^ (i + 1) := by rw [hpw, Nat.pow_succ]
      rw [← hpow]
      exact ⟨hle, by omega⟩

theorem pow_gt_self (p n : Nat) (hp : 2 ≤ p) : n < p ^ n := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ p ^ n' := Nat.pow_pos (by omega)
    calc
      n' + 1 ≤ p ^ n' := by omega
      _ < p ^ n' * 2 := by omega
      _ ≤ p ^ n' * p := Nat.mul_le_mul_left _ hp

theorem galettoT_spec (p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    p ^ galettoT p n ≤ n ∧ n < p ^ (galettoT p n + 1) := by
  unfold galettoT
  exact galettoGo_spec p n hp n 0 1 rfl (by omega) (by
    rw [Nat.one_mul]; exact pow_gt_self p n hp)

/-- Exact identity for d = 0: mu(I_{n,0}) = n for all p >= 2 and all n >= 1. -/
theorem mu_d_zero_eq_n (p n : Nat) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    muClosedForm p n 0 = n := by
  unfold muClosedForm
  rw [muSumAux_d_zero p n (galettoT p n) hp]
  have hlt := (galettoT_spec p n hp hn).2
  rw [Nat.div_eq_of_lt hlt]
  omega

/-- Constructive bound: if a < p * (d + 1), then a / p <= d. -/
theorem div_le_of_lt_mul_succ {p a d : Nat} (hlt : a < p * (d + 1)) : a / p ≤ d := by
  have h1 : p * (a / p) + a % p = a := Nat.div_add_mod a p
  by_cases hle : a / p ≤ d
  · exact hle
  · have hge : d + 1 ≤ a / p := by omega
    have hmul : p * (d + 1) ≤ p * (a / p) := Nat.mul_le_mul_left p hge
    omega

/-- Exact identity for p > n: mu(I_{n,d}) = n (sharpening Adem-Reichstein's p > n!). -/
theorem mu_p_gt_n_eq_n (p n d : Nat) (hn : 1 ≤ n) (hpgt : n < p) :
    muClosedForm p n d = n := by
  have hp : 2 ≤ p := by omega
  have ht0 : galettoT p n = 0 := by
    have ⟨hle, _⟩ := galettoT_spec p n hp hn
    cases h : galettoT p n with
    | zero => rfl
    | succ t' =>
      rw [h] at hle
      have : p ≤ p ^ (t' + 1) := by
        calc
          p = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ (t' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  unfold muClosedForm
  rw [ht0]
  simp only [muSumAux]
  rw [countGaletto_eq p d n hp]
  have hlt_mul : d + n < p * (d + 1) := by
    have h1 : n ≤ p - 1 := by omega
    have h2 : (p - 1) * 1 ≤ (p - 1) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : p * (d + 1) = (p - 1) * (d + 1) + (d + 1) := by
      calc
        p * (d + 1) = ((p - 1) + 1) * (d + 1) := by congr 1; omega
        _ = (p - 1) * (d + 1) + (d + 1) := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv_le : (d + n) / p ≤ d := div_le_of_lt_mul_succ hlt_mul
  omega

/-- Sum of quotients sum_{i=0}^{t} floor(n / p^i). -/
def sumQ (p n : Nat) : Nat → Nat
  | 0 => n
  | i + 1 => sumQ p n i + n / p ^ (i + 1)

/-- Large-d stabilization: when d * (p - 1) >= n, no generator is trimmed. -/
theorem muSumAux_large_d (p n d t : Nat) (hp : 2 ≤ p) (hd : n ≤ d * (p - 1)) :
    muSumAux p n d t = sumQ p n t := by
  have hpd : p * d = d * (p - 1) + d := by
    calc
      p * d = d * p := Nat.mul_comm p d
      _ = d * ((p - 1) + 1) := by congr 1; omega
      _ = d * (p - 1) + d := by rw [Nat.mul_add, Nat.mul_one]
  have hlt_d : ∀ q : Nat, q ≤ n → (d + q) / p ≤ d := by
    intro q hq
    have hlt : d + q < p * (d + 1) := by
      have : p * (d + 1) = p * d + p := Nat.mul_succ p d
      omega
    exact div_le_of_lt_mul_succ hlt
  induction t with
  | zero =>
    simp only [muSumAux, sumQ]
    rw [countGaletto_eq p d n hp]
    have := hlt_d n (Nat.le_refl n)
    omega
  | succ t' ih =>
    simp only [muSumAux, sumQ]
    rw [ih, countGaletto_eq p d (n / p ^ (t' + 1)) hp]
    have hle := hlt_d (n / p ^ (t' + 1)) (Nat.div_le_self _ _)
    rw [Nat.sub_eq_zero_of_le hle, Nat.sub_zero]

/-- Truncation-free degree bound: if lambda has head >= d+1, all parts >= 1,
    and sum = d + h - k, then lambda.length + k <= h. -/
theorem trunc_len_add_k_le_h (d h k x : Nat) (xs : List Nat)
    (hx : d + 1 ≤ x) (hxs : ∀ y ∈ xs, 1 ≤ y) (hsum : (x :: xs).sum = d + h - k) (hk : k ≤ d + h) :
    (x :: xs).length + k ≤ h := by
  have hlen_le_sum : ∀ ys : List Nat, (∀ y ∈ ys, 1 ≤ y) → ys.length ≤ ys.sum := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons a as ih =>
      have ha := hys a (by simp)
      have has := ih (fun y hy => hys y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]
      omega
  have hrest := hlen_le_sum xs hxs
  simp only [List.length_cons, List.sum_cons] at hsum ⊢
  omega

/-- P-integrality exclusion lemma: if a partition of d + h has leading part >= d + 1
    and every part multiplicity is divisible by p (p >= 2), then d + h = p * (d + j)
    for some 1 <= j <= h. -/
theorem all_mult_dvd_implies_excluded (p d h : Nat) (ms : List (Nat × Nat))
    (hp : 2 ≤ p)
    (hpos_m : ∀ pair ∈ ms, 1 ≤ pair.2)
    (hdvd_m : ∀ pair ∈ ms, p ∣ pair.2)
    (hlead : ∃ pair ∈ ms, d + 1 ≤ pair.1)
    (hsum : (ms.map (fun pair => pair.1 * pair.2)).sum = d + h) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ h ∧ d + h = p * (d + j) := by
  have hdvd_sum : ∀ ys : List (Nat × Nat),
      (∀ pair ∈ ys, p ∣ pair.2) → p ∣ (ys.map (fun pair => pair.1 * pair.2)).sum := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Nat.dvd_add
      · exact Nat.dvd_trans (hys a (by simp)) (Nat.dvd_mul_left a.2 a.1)
      · exact ih (fun pair hp' => hys pair (by simp [hp']))
  have hps : p ∣ d + h := by rw [← hsum]; exact hdvd_sum ms hdvd_m
  rcases hlead with ⟨⟨v, m⟩, hmem, hv⟩
  have hvm_le : v * m ≤ (ms.map (fun pair => pair.1 * pair.2)).sum := by
    clear hsum hdvd_m hpos_m hps
    induction ms with
    | nil => cases hmem
    | cons a as ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp only [List.map_cons, List.sum_cons]; omega
      · have := ih htail; simp only [List.map_cons, List.sum_cons]; omega
  have hm_pos : 1 ≤ m := hpos_m (v, m) hmem
  have hm_dvd : p ∣ m := hdvd_m (v, m) hmem
  have hm_ge_p : p ≤ m := Nat.le_of_dvd (by omega) hm_dvd
  have hdh_ge : p * (d + 1) ≤ d + h := by
    calc
      p * (d + 1) = (d + 1) * p := Nat.mul_comm _ _
      _ ≤ v * m := Nat.mul_le_mul hv hm_ge_p
      _ ≤ d + h := by rwa [← hsum]
  rcases hps with ⟨u, hu⟩
  have hu_ge : d + 1 ≤ u := Nat.le_of_mul_le_mul_left (by rwa [← hu]) (by omega)
  have hu_lt : u < d + h := by
    have : 2 * u ≤ p * u := Nat.mul_le_mul_right u hp
    omega
  exact ⟨u - d, by omega, by omega, by rw [show d + (u - d) = u by omega]; exact hu⟩

/-- Concrete certified values matching Table 1 and Galetto's Example. -/
theorem galetto_ex_2_4_0_mu : muClosedForm 2 4 0 = 4 := by decide
theorem galetto_ex_2_4_1_mu : muClosedForm 2 4 1 = 6 := by decide
theorem galetto_ex_2_7_1_mu : muClosedForm 2 7 1 = 7 := by decide
theorem galetto_ex_2_8_1_mu : muClosedForm 2 8 1 = 11 := by decide
theorem galetto_ex_2_9_2_mu : muClosedForm 2 9 2 = 12 := by decide
theorem galetto_ex_3_3_1_mu : muClosedForm 3 3 1 = 4 := by decide
theorem galetto_ex_3_6_1_mu : muClosedForm 3 6 1 = 7 := by decide
theorem galetto_ex_3_9_1_mu : muClosedForm 3 9 1 = 11 := by decide
theorem galetto_ex_3_10_2_mu : muClosedForm 3 10 2 = 12 := by decide
theorem galetto_ex_5_5_1_mu : muClosedForm 5 5 1 = 6 := by decide
theorem galetto_ex_5_10_1_mu : muClosedForm 5 10 1 = 11 := by decide
theorem galetto_ex_7_7_1_mu : muClosedForm 7 7 1 = 8 := by decide

end GalettoTruncSym
