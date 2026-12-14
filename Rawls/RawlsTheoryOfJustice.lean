/-
  A Theory of Justice, Checked in Lean
  Moral and Political Philosophy in Lean. v2.1, 2026-12-09 (Dec 8 standards; text
  fidelity pass added to v2.0 of 2026-12-08, which replaced the Nov 20 first pass).
  Formalized by Claude (AI), directed by Eric Niehaus. Checked by Claude, not yet by Eric.

  Limit, stated once: Lean proves what follows from the premises, not that the premises are true.

  Source: John Rawls, A Theory of Justice (1971; rev. ed. 1999, same section numbers). The book is
  under copyright: premises are paraphrased with section citations; no passage is quoted at length.
  Later concession checked against: Rawls, Justice as Fairness: A Restatement (2001), p. 43n and
  pp. 94-95, 120-130, as summarized by the Stanford Encyclopedia of Philosophy, "Original Position",
  supplement on the difference principle.
  Fidelity: v2.1 (2026-12-09) checks every reading against the text itself, the revised edition
  (1999): §13 pp. 65-72, §16 p. 83, §24 pp. 117-119, §26 pp. 132-133, §39 p. 220, §82 pp. 474-476.
  Every premise matches Rawls's words; no finding moved. The 2001 concession is checked through the
  Stanford Encyclopedia supplement only. The statement table in "A Theory of Justice, Checked in
  Lean" sets each premise beside its section and page.

  Scope: the original-position argument. §24 the veil of ignorance; §26 the maximin argument and
  its three conditions; §11, §13, §46 the two principles and the lexical difference principle;
  §39, §46, §82 the priority of liberty; §49 the mixed conception.
  Not checked: fair equality of opportunity (principle 2b), which the maximin argument does not
  derive; the index of primary goods itself (entered as one number, Rawls's own simplification);
  stability and the congruence argument of Part III.

  Z3 (rawls_z3.py) searched for every model below; each is checked here, which is what counts.
-/

namespace Rawls

/-! ## Primitives: the undefined terms -/

structure OP where
  /-- Basic structures of society the parties choose among. -/
  Arr    : Type
  /-- Representative social positions (§16). -/
  Pos    : Type
  /-- The parties in the original position. -/
  Party  : Type
  /-- What a party can know. -/
  K      : Type
  /-- Index of social and economic primary goods a person in position p gets under arrangement a. -/
  goods  : Arr → Pos → Int
  /-- Index of basic liberties a person in position p has under arrangement a. -/
  lib    : Arr → Pos → Int
  know   : Party → K
  choice : Party → Arr
  /-- A party's strict preference: bundle (l, x) of liberty and goods is better than (l', x'). -/
  Better : Int → Int → Int → Int → Prop
  /-- The least advantaged representative and the more advantaged one (§13's two-class case). -/
  lo     : Pos
  hi     : Pos

namespace OP
variable (S : OP)

/-! ## A. The veil of ignorance (§24) -/

/-- V1, §24: the veil strips every party of the particular facts (place, class, talents,
    conception of the good), so every party knows the same things. -/
def V1_Veil : Prop := ∀ i j, S.know i = S.know j

/-- V2, §24-§25: the parties are equally rational and reason alike, so what a party chooses is
    fixed by what it knows. -/
def V2_SameReasoning : Prop := ∃ f : S.K → S.Arr, ∀ i, S.choice i = f (S.know i)

/-- A1. §24's claim that the veil makes a unanimous choice possible: every party chooses the same. -/
theorem A1_unanimity (h1 : S.V1_Veil) (h2 : S.V2_SameReasoning) :
    ∀ i j, S.choice i = S.choice j := by
  intro i j
  obtain ⟨f, hf⟩ := h2
  rw [hf i, hf j, h1 i j]

/-! ## B. Maximin and the difference principle (§13, §26) -/

/-- `a` guarantees everyone at least `g` in goods. -/
def Guarantees (a : S.Arr) (g : Int) : Prop := ∀ p, g ≤ S.goods a p

/-- The maximin rule (§26): choose an arrangement whose worst position is at least as good as the
    worst position of every rival. The first clause of the difference principle (§13: inequalities
    to the greatest benefit of the least advantaged) is this same condition by definition, so no
    theorem is stated for it. -/
def Maximin (a : S.Arr) : Prop := ∀ b, ∃ p, ∀ q, S.goods b p ≤ S.goods a q

/-- H_LoWorst (hidden): the least advantaged representative is one fixed position, worst under
    every arrangement. §16 identifies the least advantaged this way; the formal argument needs it. -/
def H_LoWorst : Prop := ∀ a p, S.goods a S.lo ≤ S.goods a p

/-- P_CloseKnit, §13 p. 69 ("Assume further that expectations are close-knit"): no one's
    expectations can change without the least advantaged's changing too. Rawls supposes it and does
    not defend it (p. 71); the lexical principle (p. 72) is his rule for when it fails. -/
def P_CloseKnit : Prop := ∀ a b, S.goods a S.lo = S.goods b S.lo → ∀ p, S.goods a p = S.goods b p

/-- The lexical difference principle, §13: first maximize the worst off; among arrangements tied
    for the worst off, maximize the next worst off (two-class case). -/
def LexDP (a : S.Arr) : Prop :=
  S.Maximin a ∧ ∀ b, S.goods b S.lo = S.goods a S.lo → S.goods b S.hi ≤ S.goods a S.hi

/-- B1. With close-knitness, the maximin choice satisfies the lexical difference principle. -/
theorem B1_closeknit_gives_lexical_DP (hC : S.P_CloseKnit) {a : S.Arr} (ha : S.Maximin a) :
    S.LexDP a :=
  ⟨ha, fun b hb => Int.le_of_eq (hC b a hb S.hi)⟩

/-- B2. If any arrangement can guarantee a floor `g`, the maximin choice guarantees it too. -/
theorem B2_maximin_keeps_floor {a b : S.Arr} {g : Int} (ha : S.Maximin a)
    (hb : S.Guarantees b g) : S.Guarantees a g := by
  intro q
  obtain ⟨p, hp⟩ := ha b
  exact Int.le_trans (hb p) (hp q)

end OP

/-! ## C. Why maximin: the three conditions of §26, against expected utility -/

/-- Weighted sum over a list of positions. -/
def wsum {P : Type} (l : List P) (f : P → Int) : Int :=
  l.foldr (fun p acc => f p + acc) 0

theorem wsum_le {P : Type} (l : List P) (f g : P → Int) (h : ∀ p ∈ l, f p ≤ g p) :
    wsum l f ≤ wsum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    show f x + wsum xs f ≤ g x + wsum xs g
    exact Int.add_le_add (h x (List.mem_cons_self ..))
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem wsum_lt {P : Type} (l : List P) (f g : P → Int) (h : ∀ p ∈ l, f p ≤ g p)
    (p0 : P) (hp0 : p0 ∈ l) (hlt : f p0 < g p0) : wsum l f < wsum l g := by
  induction l with
  | nil => exact absurd hp0 (List.not_mem_nil)
  | cons x xs ih =>
    show f x + wsum xs f < g x + wsum xs g
    have hrest := wsum_le xs f g fun p hp => h p (List.mem_cons_of_mem _ hp)
    rcases List.mem_cons.1 hp0 with heq | hin
    · subst heq
      exact Int.add_lt_add_of_lt_of_le hlt hrest
    · have := ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hin
      exact Int.add_lt_add_of_le_of_lt (h x (List.mem_cons_self ..)) this

namespace OP
variable (S : OP)

/-- Expected utility of an arrangement: weight `w p` on position `p`, utility `u` of goods. -/
def EU (ps : List S.Pos) (w : S.Pos → Int) (u : Int → Int) (a : S.Arr) : Int :=
  wsum ps fun p => w p * u (S.goods a p)

/-- Condition 2, §26 p. 133: the chooser "cares very little, if anything" for goods above the
    minimum he can be sure of. Read here in its limiting form: he cares nothing above `g`. -/
def C2_FlatAbove (u : Int → Int) (g : Int) : Prop := ∀ x, g ≤ x → u x = u g

/-- Condition 3, §26: outcomes below the level `g` are worse than `g` (read: strictly worse). -/
def C3_WorseBelow (u : Int → Int) (g : Int) : Prop := ∀ x, x < g → u x < u g

/-- C1. Under conditions 2 and 3 at level `g`, a chooser maximizing expected utility with ANY
    weights that give every position some chance strictly prefers an arrangement guaranteeing `g`
    to one that falls below `g` anywhere. Condition 1 (no basis for probabilities) is not used. -/
theorem C1_floor_beats_risk (ps : List S.Pos) (hps : ∀ p, p ∈ ps)
    (w : S.Pos → Int) (hw : ∀ p, 0 < w p) (u : Int → Int) (g : Int)
    (h2 : C2_FlatAbove u g) (h3 : C3_WorseBelow u g)
    {a b : S.Arr} (ha : S.Guarantees a g) (hb : ∃ p, S.goods b p < g) :
    S.EU ps w u b < S.EU ps w u a := by
  obtain ⟨p0, hp0⟩ := hb
  have hle : ∀ x, u x ≤ u g := by
    intro x
    by_cases hx : g ≤ x
    · exact Int.le_of_eq (h2 x hx)
    · exact Int.le_of_lt (h3 x (by omega))
  apply wsum_lt ps _ _ _ p0 (hps p0)
  · show w p0 * u (S.goods b p0) < w p0 * u (S.goods a p0)
    rw [h2 _ (ha p0)]
    exact Int.mul_lt_mul_of_pos_left (h3 _ hp0) (hw p0)
  · intro p _
    show w p * u (S.goods b p) ≤ w p * u (S.goods a p)
    rw [h2 _ (ha p)]
    exact Int.mul_le_mul_of_nonneg_left (hle _) (Int.le_of_lt (hw p))

/-- C2. Under conditions 2 and 3 at level `g`, an arrangement guaranteeing `g` is at least as good
    in expected utility as every rival, for any non-negative weights. With `g` pinned at the
    maximin stipend (the §26 wording: the minimum one can be sure of by maximin), the maximin
    arrangements are expected-utility optimal: maximin and expected utility agree. -/
theorem C2_floor_is_optimal (ps : List S.Pos) (w : S.Pos → Int) (hw : ∀ p, 0 ≤ w p)
    (u : Int → Int) (g : Int) (h2 : C2_FlatAbove u g) (h3 : C3_WorseBelow u g)
    {a : S.Arr} (ha : S.Guarantees a g) (b : S.Arr) :
    S.EU ps w u b ≤ S.EU ps w u a := by
  have hle : ∀ x, u x ≤ u g := by
    intro x
    by_cases hx : g ≤ x
    · exact Int.le_of_eq (h2 x hx)
    · exact Int.le_of_lt (h3 x (by omega))
  apply wsum_le
  intro p _
  show w p * u (S.goods b p) ≤ w p * u (S.goods a p)
  rw [h2 _ (ha p)]
  exact Int.mul_le_mul_of_nonneg_left (hle _) (hw p)

/-- C3. Under condition 2 at level `g`, all arrangements guaranteeing `g` have the same expected
    utility. So conditions 2 and 3 justify a guaranteed floor; they give no reason to prefer the
    difference principle to any other arrangement with the same floor (the mixed conception, §49),
    nor to prefer the lexical difference principle to plain maximin. -/
theorem C3_floors_tie (ps : List S.Pos) (w : S.Pos → Int) (u : Int → Int) (g : Int)
    (h2 : C2_FlatAbove u g) {a a' : S.Arr} (ha : S.Guarantees a g) (ha' : S.Guarantees a' g) :
    S.EU ps w u a = S.EU ps w u a' := by
  unfold EU wsum
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr]
    rw [h2 _ (ha x), h2 _ (ha' x), ih]

/-! ## D. The priority of liberty (§39, §46, §82) -/

/-- `a` gives everyone at least `L` in basic liberty. -/
def LibGuarantees (a : S.Arr) (L : Int) : Prop := ∀ p, L ≤ S.lib a p

/-- Equal basic liberty, first principle (§11, §46): everyone's liberty is the same. -/
def EqualLib (a : S.Arr) : Prop := ∀ p q, S.lib a p = S.lib a q

/-- Maximin over whole positions, ranked by the party's preference over (liberty, goods):
    every rival's worst position is no better than any position of `a`. -/
def MaximinR (a : S.Arr) : Prop :=
  ∀ b, ∃ p, ∀ q, ¬ S.Better (S.lib b p) (S.goods b p) (S.lib a q) (S.goods a q)

/-- P_LibPriority, §82: above a threshold `T` of material means, any gain in basic liberty is
    preferred to any change in other goods (lexical priority once conditions are favorable). -/
def P_LibPriority (T : Int) : Prop :=
  ∀ l x l' x', T ≤ x → T ≤ x' → l < l' → S.Better l' x' l x

/-- P_Favorable, §82 p. 474 ("reasonably favorable conditions"): every position in every
    arrangement under consideration is above the threshold. -/
def P_Favorable (T : Int) : Prop := ∀ a p, T ≤ S.goods a p

/-- H_UnequalNeverHelps (hidden): every scheme of unequal liberty is beaten, for its least free
    position, by some equal scheme that guarantees more liberty than that position has. -/
def H_UnequalNeverHelps : Prop :=
  ∀ b, ¬ S.EqualLib b → ∃ e L, S.EqualLib e ∧ S.LibGuarantees e L ∧ ∃ p, S.lib b p < L

/-- D1. The priority of liberty, under favorable conditions: the maximin choice never leaves any
    position with less liberty than another arrangement guarantees to all, whatever goods it
    offers in exchange. -/
theorem D1_no_trade_of_liberty {T : Int} (hP : S.P_LibPriority T) (hF : S.P_Favorable T)
    {a b : S.Arr} {L : Int} (hb : S.LibGuarantees b L) (p : S.Pos) (hp : S.lib a p < L) :
    ¬ S.MaximinR a := by
  intro ha
  obtain ⟨p0, hp0⟩ := ha b
  have hlt : S.lib a p < S.lib b p0 := Int.lt_of_lt_of_le hp (hb p0)
  exact hp0 p (hP _ _ _ _ (hF a p) (hF b p0) hlt)

/-- D2. Equal liberty, the first principle, follows from maximin with the priority of liberty
    under favorable conditions, given the hidden premise that unequal liberty never helps. -/
theorem D2_equal_liberty {T : Int} (hP : S.P_LibPriority T) (hF : S.P_Favorable T)
    (hU : S.H_UnequalNeverHelps) {a : S.Arr} (ha : S.MaximinR a) : S.EqualLib a := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨e, L, _, he, p, hp⟩ := hU a hne
  exact S.D1_no_trade_of_liberty hP hF he p hp ha

end OP

/-! ## Models (each found by Z3, rawls_z3.py; checked here) -/

/-- The party's preference used in the models: above 3 in goods, liberty first; below, goods first. -/
def betterT3 (l x l' x' : Int) : Prop :=
  if 3 ≤ x ∧ 3 ≤ x' then (l > l' ∨ (l = l' ∧ x > x')) else x > x'

instance (l x l' x' : Int) : Decidable (betterT3 l x l' x') := by
  unfold betterT3; infer_instance

theorem betterT3_priority (l x l' x' : Int) (hx : 3 ≤ x) (hx' : 3 ≤ x') (h : l < l') :
    betterT3 l' x' l x := by
  unfold betterT3; rw [if_pos ⟨hx', hx⟩]; left; omega

/-- Build a model from goods and liberty tables, two positions (`false` = lo, `true` = hi). -/
def mk (A : Type) (goods lib : A → Bool → Int) (c : A) : OP where
  Arr := A
  Pos := Bool
  Party := Bool
  K := Unit
  goods := goods
  lib := lib
  know _ := ()
  choice _ := c
  Better := betterT3
  lo := false
  hi := true

/-! ### Q0. Consistency: every Rawls premise holds in one model

Arrangement `true` gives goods (4, 4); arrangement `false` gives (3, 5); liberty is equal (0)
everywhere; every party chooses `true`. -/

def Q0 : OP := mk Bool (fun a p => if a then 4 else if p then 5 else 3) (fun _ _ => 0) true

theorem Q0_all_premises_hold :
    Q0.V1_Veil ∧ Q0.V2_SameReasoning ∧ (∀ i, Q0.Maximin (Q0.choice i) ∧ Q0.MaximinR (Q0.choice i))
    ∧ Q0.H_LoWorst ∧ Q0.P_CloseKnit ∧ Q0.P_LibPriority 3 ∧ Q0.P_Favorable 3
    ∧ Q0.H_UnequalNeverHelps
    ∧ OP.C2_FlatAbove (fun x => if 4 ≤ x then 0 else -1) 4
    ∧ OP.C3_WorseBelow (fun x => if 4 ≤ x then 0 else -1) 4 := by
  refine ⟨fun _ _ => rfl, ⟨fun _ => true, fun _ => rfl⟩, ?_, ?_, ?_,
    fun l x l' x' => betterT3_priority l x l' x', ?_, ?_, ?_, ?_⟩
  · intro _
    show Q0.Maximin true ∧ Q0.MaximinR true
    refine ⟨?_, ?_⟩
    · intro b; exact ⟨false, fun q => by cases b <;> cases q <;> decide⟩
    · intro b
      refine ⟨false, fun q => ?_⟩
      cases b <;> cases q <;> simp [Q0, mk, betterT3]
  · intro a p; cases a <;> cases p <;> decide
  · intro a b h p
    cases a <;> cases b <;> cases p <;> simp_all [Q0, mk]
  · intro a p; cases a <;> cases p <;> decide
  · intro b hb
    exact absurd (fun p q => rfl) hb
  · intro x hx; simp [hx]
  · intro x hx; simp; omega

/-! ### Q1. Without the veil there is no unanimity

Two parties who know different things (say, their own talents) and reason alike choose differently. -/

def Q1 : OP where
  Arr := Bool
  Pos := Bool
  Party := Bool
  K := Bool
  goods _ _ := 0
  lib _ _ := 0
  know i := i
  choice i := i
  Better := betterT3
  lo := false
  hi := true

theorem Q1_no_veil_no_unanimity :
    Q1.V2_SameReasoning ∧ ¬ Q1.V1_Veil ∧ Q1.choice true ≠ Q1.choice false :=
  ⟨⟨id, fun _ => rfl⟩, fun h => Bool.noConfusion (h true false), Bool.noConfusion⟩

/-! ### Q2. Maximin without close-knitness does not give the lexical difference principle

Arrangement `true` gives (0, 0); `false` gives (0, 1). Both are maximin; only `false` meets the
lexical difference principle. -/

def Q2 : OP := mk Bool (fun a p => if a then 0 else if p then 1 else 0) (fun _ _ => 0) true

theorem Q2_maximin_not_lexical :
    Q2.H_LoWorst ∧ Q2.Maximin true ∧ ¬ Q2.LexDP true ∧ ¬ Q2.P_CloseKnit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a p; cases a <;> cases p <;> decide
  · intro b; exact ⟨false, fun q => by cases b <;> cases q <;> decide⟩
  · intro ⟨_, h⟩
    have := h false rfl
    exact absurd this (by decide)
  · intro h
    have := h true false rfl true
    exact absurd this (by decide)

/-! ### Q6. Harsanyi's objection: equal chances pick a non-maximin arrangement

`true` = difference principle (1, 1); `false` = utilitarian (0, 3). Maximin picks `true`;
expected goods with equal chances (risk-neutral utility) picks `false`. -/

def H : OP := mk Bool (fun a p => if a then 1 else if p then 3 else 0) (fun _ _ => 0) true

theorem H_maximin_DP : H.Maximin true :=
  fun b => ⟨false, fun q => by cases b <;> cases q <;> decide⟩

theorem H_utilitarian_not_maximin : ¬ H.Maximin false := by
  intro h
  obtain ⟨p, hp⟩ := h true
  have := hp false
  revert this; cases p <;> decide

theorem H_equal_chances_pick_utilitarian :
    H.EU [true, false] (fun _ => 1) id true < H.EU [true, false] (fun _ => 1) id false := by
  decide

/-! ### Q4. A fixed adequate level below the maximin stipend (§49, the mixed conception)

Three arrangements, level g* = 4. `0` = difference principle (5, 5); `1` = mixed conception:
floor 4 kept, more on top (4, 6); `2` = utilitarian with no floor (0, 7). Maximin picks `0` only.
With conditions 2 and 3 at g* = 4, `0` and `1` tie and both beat `2`; and the mixed conception has
no outcome below g*, so condition 3 fails against it. -/

def gM (a : Fin 3) (p : Bool) : Int :=
  if a = 0 then 5 else if a = 1 then (if p then 6 else 4) else (if p then 7 else 0)

def M : OP := mk (Fin 3) gM (fun _ _ => 0) 0

def uM (x : Int) : Int := if 4 ≤ x then 0 else -1

theorem M_conditions : OP.C2_FlatAbove uM 4 ∧ OP.C3_WorseBelow uM 4 := by
  constructor
  · intro x hx; simp [uM, hx]
  · intro x hx; simp [uM]; omega

theorem M_maximin_DP_only : M.Maximin (0 : Fin 3) ∧ ¬ M.Maximin (1 : Fin 3) := by
  constructor
  · intro b
    have key : ∀ (b : Fin 3) (q : Bool), gM b false ≤ gM 0 q := by decide
    exact ⟨false, fun q => key b q⟩
  · intro h
    obtain ⟨p, hp⟩ := h (0 : Fin 3)
    have := hp false
    revert this; cases p <;> decide

theorem M_DP_ties_mixed :
    M.EU [true, false] (fun _ => 1) uM (0 : Fin 3) = M.EU [true, false] (fun _ => 1) uM (1 : Fin 3) := by decide

theorem M_both_beat_utilitarian :
    M.EU [true, false] (fun _ => 1) uM (2 : Fin 3) < M.EU [true, false] (fun _ => 1) uM (1 : Fin 3) := by decide

theorem M_condition3_fails_against_mixed : M.Guarantees (1 : Fin 3) 4 := by
  intro p; cases p <;> decide

/-! ### Q5. Condition 2 read loosely: expected utility prefers the mixed conception

Stipend 5. Utility 10 per unit up to 5, then 1 per unit above (the chooser cares "little", not
nothing). `true` = difference principle (5, 5): 100. `false` = mixed (4, 16): 40 + 61 = 101. -/

def Lz : OP := mk Bool (fun a p => if a then 5 else if p then 16 else 4) (fun _ _ => 0) true

def uL (x : Int) : Int := if x ≤ 5 then 10 * x else 50 + (x - 5)

theorem Lz_loose_condition2 : OP.C3_WorseBelow uL 5 ∧ ¬ OP.C2_FlatAbove uL 5 := by
  constructor
  · intro x hx; simp [uL]; omega
  · intro h; have := h 6 (by decide); revert this; decide

theorem Lz_maximin_DP : Lz.Maximin true :=
  fun b => ⟨false, fun q => by cases b <;> cases q <;> decide⟩

theorem Lz_EU_prefers_mixed :
    Lz.EU [true, false] (fun _ => 1) uL true < Lz.EU [true, false] (fun _ => 1) uL false := by
  decide

/-! ### Q7. Below the threshold, maximin trades liberty for goods (§82's condition is needed)

One position. `true`: liberty 1, goods 0. `false`: liberty 0, goods 1. Threshold 3, not reached.
The maximin choice is `false`: less liberty for more goods. -/

def Q7 : OP := mk Bool (fun a _ => if a then 0 else 1) (fun a _ => if a then 1 else 0) false

theorem Q7_unfavorable_trade :
    Q7.P_LibPriority 3 ∧ ¬ Q7.P_Favorable 3 ∧ Q7.MaximinR false ∧ ¬ Q7.MaximinR true
    ∧ Q7.lib false false < Q7.lib true false := by
  refine ⟨fun l x l' x' => betterT3_priority l x l' x', ?_, ?_, ?_, by decide⟩
  · intro h; have := h true false; revert this; decide
  · intro b
    refine ⟨false, fun q => ?_⟩
    cases b <;> cases q <;> simp [Q7, mk, betterT3]
  · intro h
    obtain ⟨p, hp⟩ := h false
    apply hp false
    cases p <;> simp [Q7, mk, betterT3]

/-! ### Q8. Favorable conditions, yet maximin picks unequal liberty

Goods 3 everywhere. `true`: equal liberty (0, 0). `false`: unequal (1, 2), more for everyone.
The maximin choice is `false`, so equal liberty (first principle, strict reading) fails, and
the hidden premise H_UnequalNeverHelps is false here. Rawls's own priority rule (§46: a less than
equal liberty must be acceptable to those with less) is met: the least free do better under `false`. -/

def Q8 : OP := mk Bool (fun _ _ => 3) (fun a p => if a then 0 else if p then 2 else 1) false

theorem Q8_unequal_liberty_chosen :
    Q8.P_LibPriority 3 ∧ Q8.P_Favorable 3 ∧ Q8.MaximinR false ∧ ¬ Q8.MaximinR true
    ∧ ¬ Q8.EqualLib false ∧ ¬ Q8.H_UnequalNeverHelps := by
  have hP : Q8.P_LibPriority 3 := fun l x l' x' => betterT3_priority l x l' x'
  have hF : Q8.P_Favorable 3 := fun _ _ => Int.le_refl 3
  have hM : Q8.MaximinR false := by
    intro b
    refine ⟨false, fun q => ?_⟩
    cases b <;> cases q <;> simp [Q8, mk, betterT3]
  have hNE : ¬ Q8.EqualLib false := by
    intro h; have := h false true; revert this; decide
  refine ⟨hP, hF, hM, ?_, hNE, fun hU => hNE (Q8.D2_equal_liberty hP hF hU hM)⟩
  intro h
  obtain ⟨p, hp⟩ := h false
  apply hp false
  cases p <;> simp [Q8, mk, betterT3]

end Rawls

/-! ## Audit: every theorem rests only on the premises in its signature -/

#print axioms Rawls.OP.A1_unanimity
#print axioms Rawls.OP.B1_closeknit_gives_lexical_DP
#print axioms Rawls.OP.B2_maximin_keeps_floor
#print axioms Rawls.OP.C1_floor_beats_risk
#print axioms Rawls.OP.C2_floor_is_optimal
#print axioms Rawls.OP.C3_floors_tie
#print axioms Rawls.OP.D1_no_trade_of_liberty
#print axioms Rawls.OP.D2_equal_liberty
#print axioms Rawls.Q0_all_premises_hold
#print axioms Rawls.Q1_no_veil_no_unanimity
#print axioms Rawls.Q2_maximin_not_lexical
#print axioms Rawls.H_maximin_DP
#print axioms Rawls.H_utilitarian_not_maximin
#print axioms Rawls.H_equal_chances_pick_utilitarian
#print axioms Rawls.M_conditions
#print axioms Rawls.M_maximin_DP_only
#print axioms Rawls.M_DP_ties_mixed
#print axioms Rawls.M_both_beat_utilitarian
#print axioms Rawls.M_condition3_fails_against_mixed
#print axioms Rawls.Lz_loose_condition2
#print axioms Rawls.Lz_maximin_DP
#print axioms Rawls.Lz_EU_prefers_mixed
#print axioms Rawls.Q7_unfavorable_trade
#print axioms Rawls.Q8_unequal_liberty_chosen
