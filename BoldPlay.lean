import Init.Data.Rat
import Init.Data.Order
import Init.Grind.Ordered.Rat

namespace BoldPlayRat

/-!
# Bold play is optimal

## The problem
You have `x` < 1  USD and want to reach 1 USD. In each round you choose a stake `t`
(at most what you have). With probability `p` you gain `t`, and with probability
`1 - p` you lose `t`. This is an even-money bet, such as red/black in roulette.
We assume the game is not in your favour: `0 < p ≤ 1/2`.

**Claim:** for any fixed number of rounds `n`, no strategy beats *bold play*:
bet everything, or just enough to reach the target, whichever is smaller.

## Structure of the proof
1. Define strategies (`Strat`) and their winning probability (`success`).
2. Define bold play (`bold`) and a simple formula `V` for its winning probability.
3. Establish basic facts about `V`: it lies in [0, 1] and never decreases
   when capital increases.
4. `key` (the heart of the proof): making one arbitrary bet and then playing
   boldly is no better than playing boldly right away.
5. `success_le_V`: therefore no strategy does better than `V`.
6. `success_bold`: bold play actually achieves `V`.
7. Combine 5 and 6.

## Lean cheat sheet
* `theorem name (assumptions) : claim := proof`
* `by` starts a tactic proof: a list of commands that transform the *goal*
  (what is still left to prove).
* `intro x`        : "let x be arbitrary" (or "assume ...").
* `exact e`        : `e` is precisely a proof of the goal.
* `have h : P`     : prove an intermediate fact `P` and call it `h`.
* `rw [h]`         : rewrite the goal using the equation `h`.
* `rw [h] at k`    : the same, but inside the hypothesis `k`.
* `simp`           : simplify the goal. `simp only [..]` uses just the listed rules.
* `grind`          : automation that handles much of the routine algebra,
                     inequalities and case distinctions.
* `by_cases h : P` : two cases, one where `P` is true and one where it is false.
* `split`          : one case for each branch of an `if`.
* `induction n`    : prove the base case, then the step using the
                     induction hypothesis (`ih`).
* `t1 <;> t2`      : run `t2` on every goal that `t1` produces.
* `·`              : focuses on one case.
* `¬ P` means "not P". `∀` means "for all". `∃` means "there exists".

Tip: put the cursor after any line in your editor to see the goal at that point.
-/

/-! ## The game -/

/-- A strategy for `n` rounds is a decision tree: the stake for this round,
    plus what to do after a win and what to do after a loss. -/
inductive Strat : Nat → Type
  | stop : Strat 0                      -- no rounds left
  | bet {n : Nat} (stake : Rat) (win lose : Strat n) : Strat (n + 1)

/-- Probability of reaching the target with capital `x`.
    `max 0 (min s x)` forces the stake to lie between 0 and `x`. -/
def success (p : Rat) : (n : Nat) → Strat n → Rat → Rat
  | 0, .stop, x => if 1 ≤ x then 1 else 0
  | n + 1, .bet s w l, x =>
      if 1 ≤ x then 1                   -- already won
      else if x ≤ 0 then 0              -- broke
      else                              -- average over win and loss
        p * success p n w (x + max 0 (min s x)) +
          (1 - p) * success p n l (x - max 0 (min s x))

/-- Bold play: stake the smaller of the capital and the distance to the target. -/
def bold : (n : Nat) → Rat → Strat n
  | 0, _ => .stop
  | n + 1, x =>
      .bet (min x (1 - x))
        (bold n (x + min x (1 - x)))    -- continuation after a win
        (bold n (x - min x (1 - x)))    -- continuation after a loss

/-- A direct formula for the winning probability of bold play.
    Below 1/2 you bet everything: win and you have `2x`, lose and you are broke.
    Above 1/2 you bet `1 - x`: win and you are done, lose and you have `2x - 1`.
    That this formula is correct is proved later (`success_bold`). -/
def V (p : Rat) : Nat → Rat → Rat
  | 0, x => if 1 ≤ x then 1 else 0
  | n + 1, x =>
      if 1 ≤ x then 1
      else if x ≤ 0 then 0
      else if x ≤ (1 : Rat) / 2 then p * V p n (2 * x)
      else p + (1 - p) * V p n (2 * x - 1)

/-! ## Small helper facts -/

-- Spell out `min` and `max` as `if`s. `rfl` means "true by definition".
theorem min_eq' (a b : Rat) : min a b = if a ≤ b then a else b := rfl
theorem max_eq' (a b : Rat) : max a b = if a ≤ b then b else a := rfl

-- A product of non-negative numbers is non-negative. `grind` often needs
-- to be handed such products explicitly, so we give this a short name.
theorem mulnn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

-- With capital at least 1 you have already won.
theorem V_one (p : Rat) (n : Nat) (x : Rat) (h : 1 ≤ x) : V p n x = 1 := by
  -- Check `n = 0` and `n = m + 1` separately; both follow from the definition.
  cases n <;> simp [V, h]

-- With no money you cannot win.
theorem V_nonpos (p : Rat) (n : Nat) (x : Rat) (h : x ≤ 0) : V p n x = 0 := by
  have h1 : ¬ (1 ≤ x) := by grind       -- so the first `if` is false
  cases n <;> simp [V, h, h1]

-- With no rounds left and less than 1, you have lost.
theorem V_zero_lt (p x : Rat) (h : ¬ (1 ≤ x)) : V p 0 x = 0 := by
  simp [V, h]

/-! ## Properties of `V` -/

/-- `V` is a probability: it always lies between 0 and 1. -/
theorem V_bounds (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2) :
    ∀ (n : Nat) (x : Rat), 0 ≤ V p n x ∧ V p n x ≤ 1 := by
  intro n
  induction n with                      -- induction on the number of rounds
  | zero =>
    intro x
    simp only [V]                       -- `V` is either 1 or 0
    grind
  | succ n ih =>
    intro x
    have hp : 0 ≤ p := by grind
    have hq : 0 ≤ 1 - p := by grind
    -- Induction hypothesis at the two possible next capitals.
    have a := ih (2 * x)
    have b := ih (2 * x - 1)
    -- Products that `grind` needs. `.1` and `.2` pick the left and right
    -- half of an "and". `show P by ..` states and proves `P` on the spot.
    have h1 := mulnn hp a.1
    have h2 := mulnn hp (show 0 ≤ 1 - V p n (2 * x) by grind)
    have h3 := mulnn hq b.1
    have h4 := mulnn hq (show 0 ≤ 1 - V p n (2 * x - 1) by grind)
    rw [V.eq_2]                         -- unfold the `n + 1` case of `V`
    -- Go through the branches of the nested `if`s.
    split
    · grind                             -- already won
    · split
      · grind                           -- broke
      · split <;> grind                 -- lower and upper half

/-- Formula for the lower half, now including the endpoint `x = 0`. -/
theorem V_low (p : Rat) (n : Nat) (x : Rat) (h0 : 0 ≤ x) (h1 : x ≤ (1 : Rat) / 2) :
    V p (n + 1) x = p * V p n (2 * x) := by
  have hx1 : ¬ (1 ≤ x) := by grind
  -- `ite_eq_right h` simplifies an `if` whose condition is false (h : ¬ c);
  -- `ite_eq_left h` does so when the condition is true (h : c).
  rw [V.eq_2, ite_eq_right hx1]
  by_cases hx : x ≤ 0
  · -- Here `x = 0`, so both sides are 0.
    rw [ite_eq_left hx, V_nonpos p n (2 * x) (by grind)]; grind
  · rw [ite_eq_right hx, ite_eq_left h1]

/-- Formula for the upper half, including both endpoints `1/2` and `1`. -/
theorem V_high (p : Rat) (n : Nat) (x : Rat) (h0 : (1 : Rat) / 2 ≤ x) (h1 : x ≤ 1) :
    V p (n + 1) x = p + (1 - p) * V p n (2 * x - 1) := by
  by_cases hx : 1 ≤ x
  · -- Here `x = 1`: both `V`s equal 1.
    rw [V_one p (n + 1) x hx, V_one p n (2 * x - 1) (by grind)]; grind
  · have hx0 : ¬ (x ≤ 0) := by grind
    rw [V.eq_2, ite_eq_right hx, ite_eq_right hx0]
    by_cases hh : x ≤ (1 : Rat) / 2
    · -- Here `x = 1/2`: check that the two formulas agree.
      rw [ite_eq_left hh, V_one p n (2 * x) (by grind),
        V_nonpos p n (2 * x - 1) (by grind)]
      grind
    · rw [ite_eq_right hh]

/-- More capital never hurts (`V` is monotone). -/
theorem V_mono (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2) :
    ∀ (n : Nat) (x y : Rat), x ≤ y → V p n x ≤ V p n y := by
  intro n
  induction n with
  | zero =>
    intro x y hxy
    simp only [V]
    grind
  | succ n ih =>
    intro x y hxy
    have hp : 0 ≤ p := by grind
    have hq : 0 ≤ 1 - p := by grind
    -- Easy case: `y` has already won.
    by_cases hy : 1 ≤ y
    · rw [V_one p (n + 1) y hy]
      exact (V_bounds p hp0 hp1 (n + 1) x).2
    -- Easy case: `x` is broke.
    by_cases hx : x ≤ 0
    · rw [V_nonpos p (n + 1) x hx]
      exact (V_bounds p hp0 hp1 (n + 1) y).1
    -- Both in the lower half: use induction on `2x ≤ 2y`.
    by_cases hyl : y ≤ (1 : Rat) / 2
    · rw [V_low p n x (by grind) (by grind), V_low p n y (by grind) hyl]
      have h := ih (2 * x) (2 * y) (by grind)
      have := mulnn hp (show 0 ≤ V p n (2 * y) - V p n (2 * x) by grind)
      grind
    -- Both in the upper half: use induction on `2x-1 ≤ 2y-1`.
    by_cases hxh : (1 : Rat) / 2 ≤ x
    · rw [V_high p n x hxh (by grind), V_high p n y (by grind) (by grind)]
      have h := ih (2 * x - 1) (2 * y - 1) (by grind)
      have := mulnn hq (show 0 ≤ V p n (2 * y - 1) - V p n (2 * x - 1) by grind)
      grind
    -- `x` below 1/2 and `y` above: `V x ≤ p ≤ V y`.
    · rw [V_low p n x (by grind) (by grind), V_high p n y (by grind) (by grind)]
      have a := (V_bounds p hp0 hp1 n (2 * x)).2
      have b := (V_bounds p hp0 hp1 n (2 * y - 1)).1
      have h1 := mulnn hp (show 0 ≤ 1 - V p n (2 * x) by grind)
      have h2 := mulnn hq b
      grind
/-! ## The heart of the proof

We want to show (⋆):  p * Vₙ(r) + (1-p) * Vₙ(s) ≤ Vₙ₊₁((r+s)/2).

We use induction on `n`, with one lemma for each part:
* `key_zero`  : the base case
* `key_lower` : case A, both `r` and `s` at most 1/2
* `key_upper` : case B, both at least 1/2
* `key_mixed` : case C, one on each side
* `key`       : puts the four parts together
-/

/-- `KeyAt p n` is a name for the statement (⋆) with `n` rounds.
    A `Prop` is a statement; this definition does not prove it. -/
def KeyAt (p : Rat) (n : Nat) : Prop :=
  ∀ r s : Rat, 0 ≤ s → s ≤ r → r ≤ 1 →
    p * V p n r + (1 - p) * V p n s ≤ V p (n + 1) ((r + s) / 2)

/-- Base case: no rounds are left after the bet. -/
theorem key_zero (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2) :
    KeyAt p 0 := by
  have hq : 0 ≤ 1 - p := by grind
  intro r s hs0 hsr hr1                 -- `intro` looks inside `KeyAt`
  by_cases hr : 1 ≤ r
  · by_cases hs : 1 ≤ s
    · -- Both outcomes win: both sides are 1.
      rw [V_one p 0 r hr, V_one p 0 s hs,
        V_one p (0 + 1) ((r + s) / 2) (by grind)]
      grind
    · -- Only `r` wins: the left side is `p`, the right side at least `p`.
      rw [V_one p 0 r hr, V_zero_lt p s hs,
        V_high p 0 ((r + s) / 2) (by grind) (by grind)]
      have := mulnn hq (V_bounds p hp0 hp1 0 (2 * ((r + s) / 2) - 1)).1
      grind
  · -- Neither outcome wins: the left side is 0.
    have hs : ¬ (1 ≤ s) := by grind
    rw [V_zero_lt p r hr, V_zero_lt p s hs]
    have := (V_bounds p hp0 hp1 (0 + 1) ((r + s) / 2)).1
    grind

/-- Case A. `ih` says that (⋆) already holds with one round fewer. -/
theorem key_lower (p : Rat) (hp0 : 0 < p) (n : Nat) (ih : KeyAt p n)
    (r s : Rat) (hs0 : 0 ≤ s) (hsr : s ≤ r) (hA : r ≤ (1 : Rat) / 2) :
    p * V p (n + 1) r + (1 - p) * V p (n + 1) s
      ≤ V p (n + 2) ((r + s) / 2) := by
  have hp : 0 ≤ p := by grind
  -- All three terms have the form `p * (something one level down)`.
  rw [V_low p n r (by grind) hA, V_low p n s hs0 (by grind),
    V_low p (n + 1) ((r + s) / 2) (by grind) (by grind)]
  have e : 2 * ((r + s) / 2) = (2 * r + 2 * s) / 2 := by grind
  rw [e]
  -- Use (⋆) for `2r` and `2s`, then multiply it by `p`.
  have h := ih (2 * r) (2 * s) (by grind) (by grind) (by grind)
  have := mulnn hp (show 0 ≤ V p (n + 1) ((2 * r + 2 * s) / 2)
    - (p * V p n (2 * r) + (1 - p) * V p n (2 * s)) by grind)
  grind

/-- Case B. -/
theorem key_upper (p : Rat) (hp1 : p ≤ (1 : Rat) / 2) (n : Nat) (ih : KeyAt p n)
    (r s : Rat) (hB : (1 : Rat) / 2 ≤ s) (hsr : s ≤ r) (hr1 : r ≤ 1) :
    p * V p (n + 1) r + (1 - p) * V p (n + 1) s
      ≤ V p (n + 2) ((r + s) / 2) := by
  have hq : 0 ≤ 1 - p := by grind
  -- All three terms have the form `p + (1-p) * (something one level down)`.
  rw [V_high p n r (by grind) hr1, V_high p n s hB (by grind),
    V_high p (n + 1) ((r + s) / 2) (by grind) (by grind)]
  have e : 2 * ((r + s) / 2) - 1 = ((2 * r - 1) + (2 * s - 1)) / 2 := by grind
  rw [e]
  -- Use (⋆) for `2r-1` and `2s-1`, then multiply it by `1-p`.
  have h := ih (2 * r - 1) (2 * s - 1) (by grind) (by grind) (by grind)
  have := mulnn hq (show 0 ≤ V p (n + 1) (((2 * r - 1) + (2 * s - 1)) / 2)
    - (p * V p n (2 * r - 1) + (1 - p) * V p n (2 * s - 1)) by grind)
  grind

/-- Case C: `s ≤ 1/2 ≤ r`. -/
theorem key_mixed (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2)
    (n : Nat) (ih : KeyAt p n)
    (r s : Rat) (hs0 : 0 ≤ s) (hs : s ≤ (1 : Rat) / 2)
    (hr : (1 : Rat) / 2 ≤ r) (hr1 : r ≤ 1) :
    p * V p (n + 1) r + (1 - p) * V p (n + 1) s
      ≤ V p (n + 2) ((r + s) / 2) := by
  have hp : 0 ≤ p := by grind
  have hq : 0 ≤ 1 - p := by grind
  have h2p : 0 ≤ 1 - p - p := by grind  -- this is `q - p ≥ 0`
  rw [V_high p n r hr hr1, V_low p n s hs0 hs]
  -- Let `M` be the larger and `N` the smaller of `2r-1` and `2s`.
  have ⟨M, N, hN, hNM, hM, hsum, hV⟩ : ∃ M N : Rat,
      0 ≤ N ∧ N ≤ M ∧ M ≤ 1 ∧ (M + N) / 2 = r + s - (1 : Rat) / 2 ∧
      V p n (2 * r - 1) + V p n (2 * s) = V p n M + V p n N := by
    by_cases h : 2 * s ≤ 2 * r - 1
    · exact ⟨2 * r - 1, 2 * s, by grind, h, by grind, by grind, rfl⟩
    · exact ⟨2 * s, 2 * r - 1, by grind, by grind, by grind, by grind, by grind⟩
  -- (⋆) for `M` and `N`. Their average is `t = r + s - 1/2`.
  have hI := ih M N hN hNM hM
  rw [hsum] at hI
  have hY := (V_bounds p hp0 hp1 n N).1     -- 0 ≤ V N
  have hX := (V_bounds p hp0 hp1 n M).2     -- V M ≤ 1
  have hVq : p * (1 - p) * (V p n (2 * r - 1) + V p n (2 * s))
      = p * (1 - p) * (V p n M + V p n N) := by
    rw [hV]
  by_cases hm : (r + s) / 2 ≤ (1 : Rat) / 2
  · -- Starting point at most 1/2.
    rw [V_low p (n + 1) ((r + s) / 2) (by grind) hm]
    have e : 2 * ((r + s) / 2) = r + s := by grind
    rw [e, V_high p n (r + s) (by grind) (by grind)]
    rw [V_low p n (r + s - (1 : Rat) / 2) (by grind) (by grind)] at hI
    have e2 : 2 * (r + s - (1 : Rat) / 2) = 2 * (r + s) - 1 := by grind
    rw [e2] at hI
    -- difference ≥ (1-p) * (induction step) + (1-p) * V N * (q-p) ≥ 0
    have h1 := mulnn hq (show 0 ≤ p * V p n (2 * (r + s) - 1)
      - (p * V p n M + (1 - p) * V p n N) by grind)
    have h2 := mulnn (mulnn hq hY) h2p
    grind
  · -- Starting point above 1/2.
    rw [V_high p (n + 1) ((r + s) / 2) (by grind) (by grind)]
    have e : 2 * ((r + s) / 2) - 1 = r + s - 1 := by grind
    rw [e, V_low p n (r + s - 1) (by grind) (by grind)]
    rw [V_high p n (r + s - (1 : Rat) / 2) (by grind) (by grind)] at hI
    have e2 : 2 * (r + s - (1 : Rat) / 2) - 1 = 2 * (r + s - 1) := by grind
    rw [e2] at hI
    -- difference ≥ p * (induction step) + p * (q-p) * (1 - V M) ≥ 0
    have h1 := mulnn hp (show 0 ≤ p + (1 - p) * V p n (2 * (r + s - 1))
      - (p * V p n M + (1 - p) * V p n N) by grind)
    have h2 := mulnn (mulnn hp h2p) (show 0 ≤ 1 - V p n M by grind)
    grind

/-- (⋆) for every number of rounds. -/
theorem key (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2) :
    ∀ n : Nat, KeyAt p n := by
  intro n
  induction n with
  | zero => exact key_zero p hp0 hp1
  | succ n ih =>
    intro r s hs0 hsr hr1
    by_cases hA : r ≤ (1 : Rat) / 2
    · exact key_lower p hp0 n ih r s hs0 hsr hA
    by_cases hB : (1 : Rat) / 2 ≤ s
    · exact key_upper p hp1 n ih r s hB hsr hr1
    -- Otherwise `s < 1/2 < r`.
    exact key_mixed p hp0 hp1 n ih r s hs0 (by grind) (by grind) hr1

/-- The key inequality when `r` may be larger than the target. -/
theorem key' (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2)
    (n : Nat) (r s : Rat) (hs0 : 0 ≤ s) (hsr : s ≤ r) (hs1 : s ≤ 1) :
    p * V p n r + (1 - p) * V p n s ≤ V p (n + 1) ((r + s) / 2) := by
  by_cases hr : r ≤ 1
  · exact key p hp0 hp1 n r s hs0 hsr hr
  · -- Replace `r` by 1: the left side stays the same
    -- and, by monotonicity, the right side can only be larger than before.
    have h := key p hp0 hp1 n 1 s hs0 hs1 (by grind)
    rw [V_one p n 1 (by grind)] at h
    rw [V_one p n r (by grind)]
    have hm := V_mono p hp0 hp1 (n + 1) ((1 + s) / 2) ((r + s) / 2) (by grind)
    grind

/-! ## Conclusion -/

/-- Upper bound: no strategy `σ` does better than `V`. -/
theorem success_le_V (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2)
    {n : Nat} (σ : Strat n) : ∀ x : Rat, success p n σ x ≤ V p n x := by
  -- Induction on the strategy tree: assume the claim for both subtrees.
  induction σ with
  | stop =>
    intro x
    simp only [success, V]              -- both sides are identical
    exact Rat.le_refl
  | @bet n s w l ihw ihl =>             -- `@` lets us also name `n`
    intro x
    have hp : 0 ≤ p := by grind
    have hq : 0 ≤ 1 - p := by grind
    by_cases h1 : 1 ≤ x                 -- already won
    · simp only [success, ite_eq_left h1]
      rw [V_one p (n + 1) x h1]
      exact Rat.le_refl
    by_cases h0 : x ≤ 0                 -- broke
    · simp only [success, ite_eq_right h1, ite_eq_left h0]
      exact (V_bounds p hp0 hp1 (n + 1) x).1
    simp only [success, ite_eq_right h1, ite_eq_right h0]
    -- The actual (clipped) stake lies between 0 and `x`.
    have ht : 0 ≤ max 0 (min s x) ∧ max 0 (min s x) ≤ x := by
      simp only [min_eq', max_eq']
      repeat' split                     -- split every `if`
      all_goals grind
    -- From now on, call that stake simply `t`.
    generalize max 0 (min s x) = t at ht ⊢
    have a := ihw (x + t)               -- after a win, `w` is at most `V`
    have b := ihl (x - t)               -- after a loss, `l` is at most `V`
    -- And one bet followed by `V` is at most `V` (key inequality).
    have k := key' p hp0 hp1 n (x + t) (x - t) (by grind) (by grind) (by grind)
    have e : ((x + t) + (x - t)) / 2 = x := by grind
    rw [e] at k
    -- Chain the three inequalities, weighted by `p` and `1 - p`.
    have h2 := mulnn hp (show 0 ≤ V p n (x + t) - success p n w (x + t) by grind)
    have h3 := mulnn hq (show 0 ≤ V p n (x - t) - success p n l (x - t) by grind)
    grind

/-- Bold play wins with probability exactly `V`. -/
theorem success_bold (p : Rat) :
    ∀ (n : Nat) (x : Rat), success p n (bold n x) x = V p n x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [bold, success, V]
  | succ n ih =>
    intro x
    by_cases h1 : 1 ≤ x                 -- already won
    · simp only [bold, success, ite_eq_left h1]
      exact (V_one p (n + 1) x h1).symm -- `.symm` swaps the sides of `=`
    by_cases h0 : x ≤ 0                 -- broke
    · simp only [bold, success, ite_eq_right h1, ite_eq_left h0]
      exact (V_nonpos p (n + 1) x h0).symm
    simp only [bold, success, ite_eq_right h1, ite_eq_right h0]
    -- The bold stake is legal, so clipping does not change it.
    have ht : max 0 (min (min x (1 - x)) x) = min x (1 - x) := by
      simp only [min_eq', max_eq']
      repeat' split
      all_goals grind
    rw [ht, ih (x + min x (1 - x)), ih (x - min x (1 - x))]
    by_cases hh : x ≤ (1 : Rat) / 2
    · -- Lower half: stake `x`, ending with `2x` or 0.
      have hm : min x (1 - x) = x := by
        rw [min_eq', ite_eq_left (show x ≤ 1 - x by grind)]
      have e1 : x + x = 2 * x := by grind
      have e2 : x - x = 0 := by grind
      rw [hm, e1, e2, V_nonpos p n 0 (by grind), V_low p n x (by grind) hh]
      grind
    · -- Upper half: stake `1 - x`, ending with 1 or `2x - 1`.
      have hm : min x (1 - x) = 1 - x := by
        rw [min_eq', ite_eq_right (show ¬ (x ≤ 1 - x) by grind)]
      have e1 : x + (1 - x) = 1 := by grind
      have e2 : x - (1 - x) = 2 * x - 1 := by grind
      rw [hm, e1, e2, V_one p n 1 (by grind),
        V_high p n x (by grind) (by grind)]
      grind

/-- **Main theorem.** For every number of rounds, bold play is at least as good
    as any strategy. -/
theorem bold_optimal_finite (p : Rat) (hp0 : 0 < p) (hp1 : p ≤ (1 : Rat) / 2)
    (n : Nat) (σ : Strat n) (x : Rat) :
    success p n σ x ≤ success p n (bold n x) x := by
  rw [success_bold]                     -- the right side equals `V p n x`
  exact success_le_V p hp0 hp1 σ x      -- and nothing beats `V`

end BoldPlayRat
