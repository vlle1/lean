import Mathlib

noncomputable section
open Relation

namespace UpSlopes

/-! ## 1. Zeichnungen -/

abbrev Pt := ℝ × ℝ
def dh : Pt := (1, 0)
def dd : Pt := (1, 1)
def dv : Pt := (0, 1)
def Two : Set Pt := {dh, dv}
def Three : Set Pt := {dh, dd, dv}

lemma two_sub_three : Two ⊆ Three := by
  intro d hd
  simp [Two, Three] at hd ⊢
  tauto

def OnSeg (q a b : Pt) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    q.1 = a.1 + s * (b.1 - a.1) ∧ q.2 = a.2 + s * (b.2 - a.2)

/-- Geradlinige, aufwärts planare Zeichnung mit Richtungen aus `S`. -/
structure IsDrawing {α : Type*} (G : α → α → Prop) (S : Set Pt) (p : α → Pt) : Prop where
  inj : Function.Injective p
  dir : ∀ a b, G a b → ∃ d ∈ S, ∃ t : ℝ, 0 < t ∧
    (p b).1 = (p a).1 + t * d.1 ∧ (p b).2 = (p a).2 + t * d.2
  vertex : ∀ a b x, G a b → OnSeg (p x) (p a) (p b) → x = a ∨ x = b
  cross : ∀ a b c d q, G a b → G c d → (a, b) ≠ (c, d) →
    OnSeg q (p a) (p b) → OnSeg q (p c) (p d) →
    ∃ x, q = p x ∧ (x = a ∨ x = b) ∧ (x = c ∨ x = d)

def Drawable {α : Type*} (G : α → α → Prop) (S : Set Pt) : Prop :=
  ∃ p, IsDrawing G S p

def Horiz {α} (p : α → Pt) (a b : α) : Prop := (p a).1 < (p b).1 ∧ (p a).2 = (p b).2
def Vert  {α} (p : α → Pt) (a b : α) : Prop := (p a).1 = (p b).1 ∧ (p a).2 < (p b).2
def Diag  {α} (p : α → Pt) (a b : α) : Prop :=
  (p a).1 < (p b).1 ∧ (p b).1 - (p a).1 = (p b).2 - (p a).2

def ht (q : Pt) : ℝ := q.1 + q.2
def side (o q : Pt) : ℝ := (q.1 - o.1) - (q.2 - o.2)

variable {α : Type*} {G : α → α → Prop} {S : Set Pt} {p : α → Pt}

namespace IsDrawing

lemma step (h : IsDrawing G S p) (hS : S ⊆ Three) {a b : α} (e : G a b) :
    (p a).1 ≤ (p b).1 ∧ (p a).2 ≤ (p b).2 ∧ ht (p a) < ht (p b) := by
  unfold ht
  obtain ⟨d, hd, t, tpos, h1, h2⟩ := h.dir a b e
  have := hS hd
  simp only [Three, Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with rfl | rfl | rfl <;> simp [dh, dd, dv] at h1 h2 <;>
    refine ⟨by linarith, by linarith, by linarith⟩

lemma mono (h : IsDrawing G S p) (hS : S ⊆ Three) {a b : α} (r : ReflTransGen G a b) :
    (p a).1 ≤ (p b).1 ∧ (p a).2 ≤ (p b).2 := by
  induction r with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ e ih =>
    have s := h.step hS e
    exact ⟨ih.1.trans s.1, ih.2.trans s.2.1⟩

lemma classify (h : IsDrawing G S p) (hS : S ⊆ Three) {a b : α} (e : G a b) :
    Horiz p a b ∨ Diag p a b ∨ Vert p a b := by
  obtain ⟨d, hd, t, tpos, h1, h2⟩ := h.dir a b e
  have := hS hd
  simp only [Three, Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with rfl | rfl | rfl
  · simp [dh] at h1 h2
    exact Or.inl ⟨by linarith, by linarith⟩
  · simp [dd] at h1 h2
    exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · simp [dv] at h1 h2
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

lemma same_dir_le (h : IsDrawing G S p) (hS : S ⊆ Three) {u a b : α}
    (ea : G u a) (eb : G u b) (d : Pt) (s t : ℝ) (spos : 0 < s) (tpos : 0 < t)
    (hst : s ≤ t)
    (a1 : (p a).1 = (p u).1 + s * d.1) (a2 : (p a).2 = (p u).2 + s * d.2)
    (b1 : (p b).1 = (p u).1 + t * d.1) (b2 : (p b).2 = (p u).2 + t * d.2) : a = b := by
  have c : s / t * t = s := div_mul_cancel₀ s tpos.ne'
  have on : OnSeg (p a) (p u) (p b) :=
    ⟨s / t, div_nonneg spos.le tpos.le, (div_le_one tpos).2 hst,
      by rw [a1, b1]; linear_combination (-d.1) * c,
      by rw [a2, b2]; linear_combination (-d.2) * c⟩
  rcases h.vertex u b a eb on with hau | hab
  · have := (h.step hS ea).2.2
    rw [hau] at this
    exact absurd this (lt_irrefl _)
  · exact hab

lemma same_dir (h : IsDrawing G S p) (hS : S ⊆ Three) {u a b : α}
    (ea : G u a) (eb : G u b) (d : Pt) (s t : ℝ) (spos : 0 < s) (tpos : 0 < t)
    (a1 : (p a).1 = (p u).1 + s * d.1) (a2 : (p a).2 = (p u).2 + s * d.2)
    (b1 : (p b).1 = (p u).1 + t * d.1) (b2 : (p b).2 = (p u).2 + t * d.2) : a = b := by
  rcases le_total s t with hst | hts
  · exact h.same_dir_le hS ea eb d s t spos tpos hst a1 a2 b1 b2
  · exact (h.same_dir_le hS eb ea d t s tpos spos hts b1 b2 a1 a2).symm

lemma horiz_unique (h : IsDrawing G S p) (hS : S ⊆ Three) {u a b : α}
    (ea : G u a) (eb : G u b) (ha : Horiz p u a) (hb : Horiz p u b) : a = b :=
  h.same_dir hS ea eb dh ((p a).1 - (p u).1) ((p b).1 - (p u).1)
    (sub_pos.2 ha.1) (sub_pos.2 hb.1)
    (by simp [dh]) (by simp [dh, ha.2]) (by simp [dh]) (by simp [dh, hb.2])

lemma vert_unique (h : IsDrawing G S p) (hS : S ⊆ Three) {u a b : α}
    (ea : G u a) (eb : G u b) (ha : Vert p u a) (hb : Vert p u b) : a = b :=
  h.same_dir hS ea eb dv ((p a).2 - (p u).2) ((p b).2 - (p u).2)
    (sub_pos.2 ha.2) (sub_pos.2 hb.2)
    (by simp [dv, ha.1]) (by simp [dv]) (by simp [dv, hb.1]) (by simp [dv])

lemma diag_unique (h : IsDrawing G S p) (hS : S ⊆ Three) {u a b : α}
    (ea : G u a) (eb : G u b) (ha : Diag p u a) (hb : Diag p u b) : a = b :=
  h.same_dir hS ea eb dd ((p a).1 - (p u).1) ((p b).1 - (p u).1)
    (sub_pos.2 ha.1) (sub_pos.2 hb.1)
    (by simp [dd]) (by simp [dd]; linarith [ha.2])
    (by simp [dd]) (by simp [dd]; linarith [hb.2])

/-! ## 2. Lemma: Eine transitive Kante hat die mittlere Steigung -/

theorem transitive_is_diag (h : IsDrawing G S p) (hS : S ⊆ Three) {u v w : α}
    (e : G u v) (ew : G u w) (r : ReflTransGen G w v) (hne : w ≠ v) : Diag p u v := by
  have mw := h.mono hS r
  rcases h.classify hS e with he | he | he
  · exfalso
    rcases h.classify hS ew with hw | hw | hw
    · exact hne (h.horiz_unique hS ew e hw he)
    · have : (p u).2 < (p w).2 := by linarith [hw.1, hw.2]
      linarith [mw.2, he.2]
    · linarith [hw.2, mw.2, he.2]
  · exact he
  · exfalso
    rcases h.classify hS ew with hw | hw | hw
    · linarith [hw.1, mw.1, he.1]
    · linarith [hw.1, mw.1, he.1]
    · exact hne (h.vert_unique hS ew e hw he)

/-- Mit zwei Steigungen gibt es daher gar keine transitive Kante. -/
theorem no_transitive_two (h : IsDrawing G Two p) {u v w : α}
    (e : G u v) (ew : G u w) (r : ReflTransGen G w v) (hne : w ≠ v) : False := by
  have D := h.transitive_is_diag two_sub_three e ew r hne
  obtain ⟨d, hd, t, tpos, h1, h2⟩ := h.dir u v e
  have hd' : d = dh ∨ d = dv := by simpa [Two] using hd
  rcases hd' with rfl | rfl <;> simp [dh, dv] at h1 h2 <;> linarith [D.1, D.2]

/-! ## 3. Typ-1-Kanten (ohne Jordanschen Kurvensatz) -/

lemma onSeg_diag {o v q : Pt} (h1 : o.1 < v.1) (h2 : v.1 - o.1 = v.2 - o.2)
    (hq : side o q = 0) (lo : o.1 ≤ q.1) (hi : q.1 ≤ v.1) : OnSeg q o v := by
  have L : 0 < v.1 - o.1 := sub_pos.2 h1
  have hl := div_mul_cancel₀ (q.1 - o.1) L.ne'
  unfold side at hq
  refine ⟨(q.1 - o.1) / (v.1 - o.1), div_nonneg (by linarith) L.le,
    (div_le_one L).2 (by linarith), ?_, ?_⟩
  · linear_combination (-1 : ℝ) * hl
  · rw [← h2]
    linear_combination (-1 : ℝ) * hl - hq

/-- Diskreter Zwischenwertsatz: Ein Pfad kann die Seite der Kante nicht wechseln. -/
theorem cannot_cross (h : IsDrawing G S p) (hS : S ⊆ Three) {u v m : α}
    (e : G u v) (hD : Diag p u v) (rmv : ReflTransGen G m v) (hmv : m ≠ v)
    (σ : ℝ) (hσ : σ ≠ 0) (hm : 0 < σ * side (p u) (p m))
    {w : α} (r : ReflTransGen G w m) (uw : ReflTransGen G u w)
    (hum : ht (p u) < ht (p w)) (hw : σ * side (p u) (p w) < 0) : False := by
  revert uw hum hw
  induction r using ReflTransGen.head_induction_on with
  | refl => intro _ _ hw; linarith
  | @head c d e' r ih =>
    intro uw hum hw
    have st := h.step hS e'
    by_cases hd : σ * side (p u) (p d) < 0
    · exact ih (uw.tail e') (hum.trans st.2.2) hd
    push_neg at hd
    have pos : 0 < σ * side (p u) (p d) - σ * side (p u) (p c) := by linarith
    obtain ⟨s, s0, s1, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        side (p u) (p c) + s * (side (p u) (p d) - side (p u) (p c)) = 0 := by
      refine ⟨-(σ * side (p u) (p c)) /
          (σ * side (p u) (p d) - σ * side (p u) (p c)),
        div_nonneg (by linarith) pos.le, (div_le_one pos).2 (by linarith), ?_⟩
      apply mul_left_cancel₀ hσ
      rw [mul_zero]
      have := div_mul_cancel₀ (-(σ * side (p u) (p c))) pos.ne'
      linear_combination this
    obtain ⟨q, q1, q2⟩ : ∃ q : Pt,
        q.1 = (p c).1 + s * ((p d).1 - (p c).1) ∧
        q.2 = (p c).2 + s * ((p d).2 - (p c).2) := ⟨(_, _), rfl, rfl⟩
    have fq : side (p u) q = 0 := by
      simp only [side] at hs ⊢
      rw [q1, q2]
      linear_combination hs
    have mu := h.mono hS uw
    have md := h.mono hS (r.trans rmv)
    have a1 : 0 ≤ s * ((p d).1 - (p c).1) := mul_nonneg s0 (sub_nonneg.2 st.1)
    have a2 : s * ((p d).1 - (p c).1) ≤ (p d).1 - (p c).1 :=
      mul_le_of_le_one_left (sub_nonneg.2 st.1) s1
    have on_uv : OnSeg q (p u) (p v) :=
      onSeg_diag hD.1 hD.2 fq (by linarith [mu.1]) (by linarith [md.1])
    have on_cd : OnSeg q (p c) (p d) := ⟨s, s0, s1, q1, q2⟩
    have hcu : c ≠ u := by
      rintro rfl
      exact lt_irrefl _ hum
    obtain ⟨x, -, hx1, hx2⟩ :=
      h.cross c d u v q e' e (fun hh => hcu (congrArg Prod.fst hh)) on_cd on_uv
    have hcd : ht (p c) < ht (p d) := st.2.2
    have hdv : ht (p d) ≤ ht (p v) := add_le_add md.1 md.2
    rcases hx2 with rfl | rfl <;> rcases hx1 with h' | h'
    · exact hcu h'.symm
    · rw [← h'] at hcd; linarith
    · rw [← h'] at hcd; linarith
    · apply hmv
      have dm := h.mono hS r
      have mv := h.mono hS rmv
      rw [← h'] at dm
      exact h.inj (Prod.ext (le_antisymm mv.1 dm.1) (le_antisymm mv.2 dm.2))

lemma type1_core (h : IsDrawing G S p) (hS : S ⊆ Three) {u v a b m : α}
    (e : G u v) (hD : Diag p u v) (ea : G u a) (eb : G u b)
    (ha : Horiz p u a) (hb : Vert p u b)
    (ram : ReflTransGen G a m) (rbm : ReflTransGen G b m)
    (rmv : ReflTransGen G m v) (hmv : m ≠ v) : False := by
  have sa : 0 < side (p u) (p a) := by unfold side; linarith [ha.1, ha.2]
  have sb : side (p u) (p b) < 0 := by unfold side; linarith [hb.1, hb.2]
  have ua := h.step hS ea
  have ub := h.step hS eb
  rcases lt_trichotomy (side (p u) (p m)) 0 with hm | hm | hm
  · exact h.cannot_cross hS e hD rmv hmv (-1) (by norm_num) (by linarith)
      ram (.single ea) ua.2.2 (by linarith)
  · have um := h.mono hS ((ReflTransGen.single ea).trans ram)
    have mv := h.mono hS rmv
    have on := onSeg_diag hD.1 hD.2 hm um.1 mv.1
    rcases h.vertex u v m e on with hh | hh
    · have am := h.mono hS ram
      rw [hh] at am
      have := ua.2.2
      unfold ht at this
      linarith [am.1, am.2]
    · exact hmv hh
  · exact h.cannot_cross hS e hD rmv hmv 1 one_ne_zero (by linarith)
      rbm (.single eb) ub.2.2 (by linarith)

/-- `u → v` transitiv, `u` hat zwei weitere Ausgänge, die sich in `m` wieder treffen. -/
theorem no_type1 (h : IsDrawing G S p) (hS : S ⊆ Three) {u v a b m : α}
    (e : G u v) (ea : G u a) (eb : G u b)
    (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v)
    (ram : ReflTransGen G a m) (rbm : ReflTransGen G b m)
    (rmv : ReflTransGen G m v) (hmv : m ≠ v) : False := by
  have hD := h.transitive_is_diag hS e ea (ram.trans rmv) hav
  have na : ¬Diag p u a := fun d => hav (h.diag_unique hS ea e d hD)
  have nb : ¬Diag p u b := fun d => hbv (h.diag_unique hS eb e d hD)
  rcases h.classify hS ea with ha | ha | ha <;>
    rcases h.classify hS eb with hb | hb | hb
  · exact hab (h.horiz_unique hS ea eb ha hb)
  · exact nb hb
  · exact h.type1_core hS e hD ea eb ha hb ram rbm rmv hmv
  · exact na ha
  · exact na ha
  · exact na ha
  · exact h.type1_core hS e hD eb ea hb ha rbm ram rmv hmv
  · exact nb hb
  · exact hab (h.vert_unique hS ea eb ha hb)

/-- Einschränkung auf Teilgraphen. -/
lemma comap {β : Type*} {G' : β → β → Prop} (h : IsDrawing G S p) (f : β → α)
    (hf : Function.Injective f) (hE : ∀ a b, G' a b → G (f a) (f b)) :
    IsDrawing G' S (p ∘ f) where
  inj := h.inj.comp hf
  dir a b e := h.dir _ _ (hE a b e)
  vertex a b x e o := (h.vertex _ _ _ (hE a b e) o).imp (@hf _ _) (@hf _ _)
  cross a b c d q e1 e2 ne o1 o2 := by
    have ne' : (f a, f b) ≠ (f c, f d) := by
      intro heq
      apply ne
      rw [Prod.mk.injEq] at heq ⊢
      exact ⟨hf heq.1, hf heq.2⟩
    obtain ⟨x, hq, h1, h2⟩ := h.cross _ _ _ _ q (hE a b e1) (hE c d e2) ne' o1 o2
    rcases h1 with rfl | rfl
    · exact ⟨a, hq, Or.inl rfl, h2.imp (@hf _ _) (@hf _ _)⟩
    · exact ⟨b, hq, Or.inr rfl, h2.imp (@hf _ _) (@hf _ _)⟩

end IsDrawing

/-! ## 4. Serien-parallele Graphen -/

inductive SP
  | edge
  | ser (A B : SP)
  | par (A B : SP)

namespace SP

def Inner : SP → Type
  | .edge => Empty
  | .ser A B => Inner A ⊕ Unit ⊕ Inner B
  | .par A B => Inner A ⊕ Inner B

abbrev Vtx (G : SP) := Bool ⊕ G.Inner
def src {G : SP} : G.Vtx := .inl false
def snk {G : SP} : G.Vtx := .inl true

def serL (A B : SP) : A.Vtx → (ser A B).Vtx
  | .inl false => .inl false
  | .inl true => .inr (.inr (.inl ()))
  | .inr i => .inr (.inl i)
def serR (A B : SP) : B.Vtx → (ser A B).Vtx
  | .inl false => .inr (.inr (.inl ()))
  | .inl true => .inl true
  | .inr i => .inr (.inr (.inr i))
def parL (A B : SP) : A.Vtx → (par A B).Vtx
  | .inl x => .inl x
  | .inr i => .inr (.inl i)
def parR (A B : SP) : B.Vtx → (par A B).Vtx
  | .inl x => .inl x
  | .inr i => .inr (.inr i)

lemma serL_inj (A B) : Function.Injective (serL A B) := by
  rintro ((_|_)|i) ((_|_)|j) h <;> simp_all [serL]
lemma serR_inj (A B) : Function.Injective (serR A B) := by
  rintro ((_|_)|i) ((_|_)|j) h <;> simp_all [serR]
lemma parL_inj (A B) : Function.Injective (parL A B) := by
  rintro (x|i) (y|j) h <;> simp_all [parL]
lemma parR_inj (A B) : Function.Injective (parR A B) := by
  rintro (x|i) (y|j) h <;> simp_all [parR]

def Adj : (G : SP) → G.Vtx → G.Vtx → Prop
  | .edge, x, y => x = src ∧ y = snk
  | .ser A B, x, y =>
      (∃ a b, Adj A a b ∧ x = serL A B a ∧ y = serL A B b) ∨
      (∃ a b, Adj B a b ∧ x = serR A B a ∧ y = serR A B b)
  | .par A B, x, y =>
      (∃ a b, Adj A a b ∧ x = parL A B a ∧ y = parL A B b) ∨
      (∃ a b, Adj B a b ∧ x = parR A B a ∧ y = parR A B b)

def hasST : SP → Prop
  | .edge => True
  | .ser _ _ => False
  | .par A B => hasST A ∨ hasST B

/-- Keine Doppelkanten. -/
def Simple : SP → Prop
  | .edge => True
  | .ser A B => Simple A ∧ Simple B
  | .par A B => Simple A ∧ Simple B ∧ ¬(hasST A ∧ hasST B)

def outS : SP → ℕ
  | .edge => 1
  | .ser A _ => outS A
  | .par A B => outS A + outS B
def inT : SP → ℕ
  | .edge => 1
  | .ser _ B => inT B
  | .par A B => inT A + inT B

def MaxDeg (k : ℕ) : SP → Prop
  | .edge => 1 ≤ k
  | .ser A B => MaxDeg k A ∧ MaxDeg k B
  | .par A B => MaxDeg k A ∧ MaxDeg k B ∧ outS A + outS B ≤ k ∧ inT A + inT B ≤ k

def NoTransitive : SP → Prop
  | .edge => True
  | .ser A B => NoTransitive A ∧ NoTransitive B
  | .par A B => NoTransitive A ∧ NoTransitive B ∧ ¬hasST A ∧ ¬hasST B

def isBad1 : SP → SP → Prop
  | .edge, .ser C D => outS (.ser C D) = 2 ∨ inT (.ser C D) = 2
  | _, _ => False

def NoBad1 : SP → Prop
  | .edge => True
  | .ser A B => NoBad1 A ∧ NoBad1 B
  | .par A B => NoBad1 A ∧ NoBad1 B ∧ ¬isBad1 A B ∧ ¬isBad1 B A

lemma hasST_adj (G : SP) : G.hasST → G.Adj src snk := by
  induction G with
  | edge => intro _; exact ⟨rfl, rfl⟩
  | ser A B _ _ => intro h; exact h.elim
  | par A B ihA ihB =>
    rintro (h | h)
    · exact Or.inl ⟨src, snk, ihA h, rfl, rfl⟩
    · exact Or.inr ⟨src, snk, ihB h, rfl, rfl⟩

lemma first_step (G : SP) : ∃ w, G.Adj src w ∧ ReflTransGen G.Adj w snk ∧
    (¬G.hasST → w ≠ snk) := by
  induction G with
  | edge => exact ⟨snk, ⟨rfl, rfl⟩, .refl, fun h => (h trivial).elim⟩
  | ser A B ihA ihB =>
    obtain ⟨a, ea, ra, -⟩ := ihA
    obtain ⟨b, eb, rb, -⟩ := ihB
    have l : ReflTransGen (ser A B).Adj (serL A B a) (serL A B snk) :=
      ReflTransGen.lift (serL A B) (fun x y e => Or.inl ⟨x, y, e, rfl, rfl⟩) ra
    have r : ReflTransGen (ser A B).Adj (serR A B src) (serR A B snk) :=
      ReflTransGen.lift (serR A B) (fun x y e => Or.inr ⟨x, y, e, rfl, rfl⟩)
        (ReflTransGen.head eb rb)
    refine ⟨serL A B a, Or.inl ⟨src, a, ea, rfl, rfl⟩, l.trans r, fun _ => ?_⟩
    rcases a with (_|_)|i <;> simp [serL, snk]
  | par A B ihA _ =>
    obtain ⟨a, ea, ra, na⟩ := ihA
    refine ⟨parL A B a, Or.inl ⟨src, a, ea, rfl, rfl⟩,
      ReflTransGen.lift (parL A B) (fun x y e => Or.inl ⟨x, y, e, rfl, rfl⟩) ra, ?_⟩
    intro n heq
    exact na (fun hA => n (Or.inl hA)) (parL_inj A B heq)

/-! ### Notwendigkeit: keine transitive Kante bei zwei Steigungen -/

theorem necessary_noTransitive (G : SP) (hs : G.Simple) :
    Drawable G.Adj Two → G.NoTransitive := by
  induction G with
  | edge => intro _; trivial
  | ser A B ihA ihB =>
    rintro ⟨p, h⟩
    exact ⟨ihA hs.1 ⟨_, h.comap (serL A B) (serL_inj A B)
              (fun a b e => Or.inl ⟨a, b, e, rfl, rfl⟩)⟩,
           ihB hs.2 ⟨_, h.comap (serR A B) (serR_inj A B)
              (fun a b e => Or.inr ⟨a, b, e, rfl, rfl⟩)⟩⟩
  | par A B ihA ihB =>
    rintro ⟨p, h⟩
    refine ⟨ihA hs.1 ⟨_, h.comap (parL A B) (parL_inj A B)
              (fun a b e => Or.inl ⟨a, b, e, rfl, rfl⟩)⟩,
            ihB hs.2.1 ⟨_, h.comap (parR A B) (parR_inj A B)
              (fun a b e => Or.inr ⟨a, b, e, rfl, rfl⟩)⟩, ?_, ?_⟩
    · intro hA
      obtain ⟨w, ew, r, n⟩ := first_step B
      have hB : ¬B.hasST := fun hB => hs.2.2 ⟨hA, hB⟩
      exact h.no_transitive_two (u := src) (v := snk) (w := parR A B w)
        (Or.inl ⟨src, snk, hasST_adj A hA, rfl, rfl⟩)
        (Or.inr ⟨src, w, ew, rfl, rfl⟩)
        (ReflTransGen.lift (parR A B) (fun x y e => Or.inr ⟨x, y, e, rfl, rfl⟩) r)
        (fun heq => n hB (parR_inj A B heq))
    · intro hB
      obtain ⟨w, ew, r, n⟩ := first_step A
      have hA : ¬A.hasST := fun hA => hs.2.2 ⟨hA, hB⟩
      exact h.no_transitive_two (u := src) (v := snk) (w := parL A B w)
        (Or.inr ⟨src, snk, hasST_adj B hB, rfl, rfl⟩)
        (Or.inl ⟨src, w, ew, rfl, rfl⟩)
        (ReflTransGen.lift (parL A B) (fun x y e => Or.inl ⟨x, y, e, rfl, rfl⟩) r)
        (fun heq => n hA (parL_inj A B heq))

/-! ### Die Hauptsätze -/

theorem up2p_iff (G : SP) (hs : G.Simple) :
    Drawable G.Adj Two ↔ G.MaxDeg 2 ∧ G.NoTransitive := by
  constructor
  · intro h
    exact ⟨sorry, necessary_noTransitive G hs h⟩
  · sorry

theorem up3p_iff (G : SP) (hs : G.Simple) :
    Drawable G.Adj Three ↔ G.MaxDeg 3 ∧ G.NoBad1 := by
  sorry

end SP

/-! ## 5. Konstruktion für zwei Steigungen -/

/-- `par M N`: M unten rechts, N oben links; `point` ist ein einzelner Knoten. -/
inductive Good2
  | point
  | q
  | ser (A B : Good2)
  | par (M N : Good2)

namespace Good2

abbrev Seg := (ℕ × ℕ) × (ℕ × ℕ)

def width : Good2 → ℕ
  | point => 0
  | q => 1
  | ser A B => width A + width B
  | par M N => width M + width N + 1

def height : Good2 → ℕ
  | point => 0
  | q => 0
  | ser A B => height A + height B
  | par M N => height M + height N + 1

def move (d : ℕ × ℕ) (s : Seg) : Seg :=
  ((s.1.1 + d.1, s.1.2 + d.2), (s.2.1 + d.1, s.2.2 + d.2))

def segs : Good2 → List Seg
  | point => []
  | q => [((0, 0), (1, 0))]
  | ser A B => segs A ++ (segs B).map (move (width A, height A))
  | par M N =>
      (segs M).map (move (width N + 1, 0)) ++
      (segs N).map (move (0, height M + 1)) ++
      [ ((0, 0), (width N + 1, 0)),
        ((0, 0), (0, height M + 1)),
        ((width N + 1 + width M, height M),
         (width N + 1 + width M, height M + 1 + height N)),
        ((width N, height M + 1 + height N),
         (width N + 1 + width M, height M + 1 + height N)) ]

/-- Achsenparallel, aufwärts und innerhalb der Box. -/
def Ok (W H : ℕ) (s : Seg) : Prop :=
  (s.1.1 < s.2.1 ∧ s.1.2 = s.2.2 ∨ s.1.1 = s.2.1 ∧ s.1.2 < s.2.2) ∧
  s.2.1 ≤ W ∧ s.2.2 ≤ H

lemma Ok.move {W H W' H' : ℕ} {s : Seg} (o : Ok W H s) (d : ℕ × ℕ)
    (hW : W + d.1 ≤ W') (hH : H + d.2 ≤ H') : Ok W' H' (Good2.move d s) := by
  obtain ⟨a, b, c⟩ := o
  unfold Ok Good2.move
  dsimp only
  omega

theorem segs_ok (G : Good2) : ∀ s ∈ G.segs, Ok G.width G.height s := by
  induction G with
  | point => simp [segs]
  | q =>
    intro s hs
    simp [segs] at hs
    subst hs
    simp [Ok, width, height]
  | ser A B ihA ihB =>
    intro s hs
    simp only [segs, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨t, ht', rfl⟩
    · obtain ⟨a, b, c⟩ := ihA s hs
      refine ⟨a, ?_, ?_⟩ <;> dsimp only [width, height] <;> omega
    · exact Ok.move (ihB t ht') _ (by dsimp only [width]; omega)
        (by dsimp only [height]; omega)
  | par M N ihM ihN =>
    intro s hs
    simp only [segs, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with (⟨t, ht', rfl⟩ | ⟨t, ht', rfl⟩) | rfl | rfl | rfl | rfl
    · exact Ok.move (ihM t ht') _ (by dsimp only [width]; omega)
        (by dsimp only [height]; omega)
    · exact Ok.move (ihN t ht') _ (by dsimp only [width]; omega)
        (by dsimp only [height]; omega)
    all_goals
      unfold Ok
      dsimp only [width, height]
      omega

end Good2
end UpSlopes
