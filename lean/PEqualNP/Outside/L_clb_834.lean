import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_834_aux.G

abbrev Q (b c : ℕ) := Fin b × Bool × (Fin c → Bool)
abbrev V (b c : ℕ) := Bool ⊕ Q b c

def par {c : ℕ} (u v : Fin c → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun t => u t = true ∧ v t = true)).card)

def blk {b c : ℕ} (x : Fin (b * c) → Bool) (i : Fin b) : Fin c → Bool :=
  fun t => x (finProdFinEquiv (i, t))

def aok {b c : ℕ} (x : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  blk x q.1 = q.2.2 ∧ (q.1.val = 0 → q.2.1 = false)

def eok {b c : ℕ} (y : Fin (b * c) → Bool) (q : Q b c) : Prop :=
  q.1.val + 1 = b → xor q.2.1 (par q.2.2 (blk y q.1)) = true

def link {b c : ℕ} (y : Fin (b * c) → Bool) (q r : Q b c) : Prop :=
  (r.1.val = q.1.val + 1 ∧ r.2.1 = xor q.2.1 (par q.2.2 (blk y q.1))) ∨
  (q.1.val = r.1.val + 1 ∧ q.2.1 = xor r.2.1 (par r.2.2 (blk y r.1))) ∨
  q.1.val + 2 ≤ r.1.val ∨ r.1.val + 2 ≤ q.1.val

def Adj {b c : ℕ} (x y : Fin (b * c) → Bool) : V b c → V b c → Prop
  | .inl a, .inl a' => a ≠ a'
  | .inl false, .inr q => aok x q
  | .inr q, .inl false => aok x q
  | .inl true, .inr q => eok y q
  | .inr q, .inl true => eok y q
  | .inr q, .inr r => link y q r

lemma adj_symm {b c : ℕ} (x y : Fin (b * c) → Bool) (v w : V b c) :
    Adj x y v w → Adj x y w v := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;> simp only [Adj] <;> intro h <;>
    first
    | exact h
    | exact Ne.symm h
    | (unfold link at *; tauto)

lemma adj_indep {b c : ℕ} (v w : V b c) :
    (∀ x x' y : Fin (b * c) → Bool, Adj x y v w ↔ Adj x' y v w) ∨
    (∀ x y y' : Fin (b * c) → Bool, Adj x y v w ↔ Adj x y' v w) := by
  rcases v with (_ | _) | q <;> rcases w with (_ | _) | r <;>
    first
    | (left; intros; exact Iff.rfl)
    | (right; intros; exact Iff.rfl)

lemma tri_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

lemma tri_lt {i j M : ℕ} (h : i < j) (hM : j < M) :
    j * (j - 1) / 2 + i < M * (M - 1) / 2 := by
  have h1 := Nat.triangle_succ j
  have h2 := tri_mono (show j + 1 ≤ M by omega)
  omega

lemma tri_inj {i j i' j' : ℕ} (h : i < j) (h' : i' < j')
    (he : j * (j - 1) / 2 + i = j' * (j' - 1) / 2 + i') : j = j' ∧ i = i' := by
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have h1 := Nat.triangle_succ j
    have h2 := tri_mono (show j + 1 ≤ j' by omega)
    omega
  · subst hl; omega
  · have h1 := Nat.triangle_succ j'
    have h2 := tri_mono (show j' + 1 ≤ j by omega)
    omega

noncomputable def enc {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    List Bool := by
  classical exact (List.ofFn (fun p : Fin (N.choose 2) => decide (∃ i j : Fin N,
    (i : ℕ) < (j : ℕ) ∧ (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p.val ∧ Adj x y (σ i) (σ j))))

lemma enc_length {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) :
    (enc σ x y).length = N.choose 2 := by simp [enc]

lemma enc_getD_lt {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (p : ℕ)
    (hp : p < N.choose 2) : (enc σ x y).getD p false = true ↔
      ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p ∧ Adj x y (σ i) (σ j) := by
  simp [enc, List.getD_eq_getElem?_getD, hp]

lemma enc_getD {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (i j : Fin N)
    (h : (i : ℕ) < (j : ℕ)) :
    (enc σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true ↔
      Adj x y (σ i) (σ j) := by
  rw [enc_getD_lt σ x y _ (by rw [Nat.choose_two_right]; exact tri_lt h j.isLt)]
  constructor
  · rintro ⟨i', j', h', he, ha⟩
    obtain ⟨hj, hi⟩ := tri_inj h' h he
    rw [Fin.ext hj, Fin.ext hi] at ha
    exact ha
  · intro ha
    exact ⟨i, j, h, rfl, ha⟩

lemma enc_indep {b c N : ℕ} (σ : Fin N ≃ V b c) (p : ℕ) :
    (∀ x x' y : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x' y).getD p false) ∨
    (∀ x y y' : Fin (b * c) → Bool, (enc σ x y).getD p false = (enc σ x y').getD p false) := by
  by_cases hp : p < N.choose 2
  · by_cases hex : ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧
        (j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ) = p
    · obtain ⟨i, j, hij, rfl⟩ := hex
      rcases adj_indep (σ i) (σ j) with h | h
      · left; intro x x' y
        apply Bool.eq_iff_iff.2
        rw [enc_getD σ _ _ _ _ hij, enc_getD σ _ _ _ _ hij]
        exact h x x' y
      · right; intro x y y'
        apply Bool.eq_iff_iff.2
        rw [enc_getD σ _ _ _ _ hij, enc_getD σ _ _ _ _ hij]
        exact h x y y'
    · left; intro x x' y
      apply Bool.eq_iff_iff.2
      rw [enc_getD_lt σ _ _ _ hp, enc_getD_lt σ _ _ _ hp]
      constructor <;> rintro ⟨i, j, h1, h2, -⟩ <;> exact absurd ⟨i, j, h1, h2⟩ hex
  · left; intro x x' y
    rw [List.getD_eq_default _ _ (by rw [enc_length]; omega),
      List.getD_eq_default _ _ (by rw [enc_length]; omega)]

lemma clique_transfer {b c N : ℕ} (σ : Fin N ≃ V b c) (x y : Fin (b * c) → Bool) (k : ℕ) :
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (enc σ x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
    (∃ T : Finset (V b c), T.card = k ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) := by
  constructor
  · rintro ⟨S, hS, hadj⟩
    refine ⟨S.map σ.toEmbedding, by simp [hS], ?_⟩
    intro p hp q hq hpq
    rw [Finset.mem_map_equiv] at hp hq
    have hne : σ.symm p ≠ σ.symm q := fun h => hpq (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · have := hadj _ hp _ hq h
      rw [enc_getD σ x y _ _ h] at this; simpa using this
    · have := hadj _ hq _ hp h
      rw [enc_getD σ x y _ _ h] at this; simp at this; exact adj_symm _ _ _ _ this
  · rintro ⟨T, hT, hadj⟩
    refine ⟨T.map σ.symm.toEmbedding, by simp [hT], ?_⟩
    intro u hu v hv huv
    rw [Finset.mem_map_equiv] at hu hv
    simp only [Equiv.symm_symm] at hu hv
    rw [enc_getD σ x y _ _ huv]
    exact hadj _ hu _ hv (fun h => (Fin.ne_of_lt huv) (σ.injective h))

lemma card_V (b c : ℕ) : Fintype.card (V b c) = 2 + b * 2 ^ (c + 1) := by
  simp only [V, Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, pow_succ]
  ring

section core
variable {b c : ℕ} (x y : Fin (b * c) → Bool)

def nb (i : Fin b) : ℕ := (Finset.univ.filter (fun t => blk x i t = true ∧ blk y i t = true)).card

def nb' (k : ℕ) : ℕ := if h : k < b then nb x y ⟨k, h⟩ else 0

def P (k : ℕ) : Bool := decide (Odd (∑ k' ∈ Finset.range k, nb' x y k'))

lemma total_eq : (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card =
    ∑ k ∈ Finset.range b, nb' x y k := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.card_filter, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [nb', i.isLt, ↓reduceDIte, Fin.eta, nb]
  rw [Finset.card_filter]
  rfl

lemma P_zero : P x y 0 = false := by simp [P]

lemma P_succ (i : Fin b) :
    P x y (i.val + 1) = xor (P x y i.val) (par (blk x i) (blk y i)) := by
  unfold P
  have hj : nb' x y i.val = nb x y i := by
    simp only [nb', i.isLt, ↓reduceDIte, Fin.eta]
  have hp : par (blk x i) (blk y i) = decide (Odd (nb x y i)) := rfl
  rw [hp, Finset.sum_range_succ, hj]
  by_cases h1 : Odd (∑ k ∈ Finset.range i.val, nb' x y k) <;>
    by_cases h2 : Odd (nb x y i) <;> simp [h1, h2, Nat.odd_add, ← Nat.not_odd_iff_even]

lemma P_last : P x y b =
    decide (Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card) := by
  unfold P; rw [total_eq]

lemma core (hb : 0 < b) :
    (∃ T : Finset (V b c), T.card = b + 2 ∧ ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Adj x y p q) ↔
    Odd (Finset.univ.filter (fun k : Fin (b * c) => x k = true ∧ y k = true)).card := by
  constructor
  · rintro ⟨T, hT, hadj⟩
    have hsum := Finset.card_toLeft_add_card_toRight (u := T)
    have hL : T.toLeft.card ≤ 2 := by simpa using Finset.card_le_univ T.toLeft
    have hinj : Set.InjOn (fun q : Q b c => q.1) T.toRight := by
      intro q hq r hr hqr
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_toRight] at hq hr
      have := hadj _ hq _ hr (fun h => hne (Sum.inr_injective h))
      simp only [Adj, link] at this
      have : q.1.val = r.1.val := congrArg Fin.val hqr
      omega
    have hR : T.toRight.card ≤ b := by
      simpa using Finset.card_le_card_of_injOn (fun q : Q b c => q.1)
        (t := (Finset.univ : Finset (Fin b))) (fun _ _ => Finset.mem_univ _) hinj
    have hL2 : T.toLeft = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    have hR2 : T.toRight.image (fun q : Q b c => q.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj]; simp; omega)
    have hA : Sum.inl false ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hB : Sum.inl true ∈ T := by
      rw [← Finset.mem_toLeft, hL2]; exact Finset.mem_univ _
    have hg : ∀ i : Fin b, ∃ q : Q b c, Sum.inr q ∈ T ∧ q.1 = i := by
      intro i
      have : i ∈ T.toRight.image (fun q : Q b c => q.1) := by rw [hR2]; exact Finset.mem_univ _
      obtain ⟨q, hq, hqi⟩ := Finset.mem_image.1 this
      exact ⟨q, Finset.mem_toRight.1 hq, hqi⟩
    choose g hgT hgi using hg
    have hgA : ∀ i, blk x i = (g i).2.2 ∧ (i.val = 0 → (g i).2.1 = false) := by
      intro i
      have := hadj _ hA _ (hgT i) (by simp)
      simp only [Adj, aok] at this
      rw [hgi] at this; exact this
    have hgB : ∀ i, (i.val + 1 = b → xor (g i).2.1 (par (g i).2.2 (blk y i)) = true) := by
      intro i
      have := hadj _ hB _ (hgT i) (by simp)
      simp only [Adj, eok] at this
      rw [hgi] at this; exact this
    have hs : ∀ k (hk : k < b), (g ⟨k, hk⟩).2.1 = P x y k := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [P_zero]
        exact (hgA _).2 rfl
      | succ k ih =>
        intro hk
        have hl := hadj _ (hgT ⟨k, by omega⟩) _ (hgT ⟨k + 1, hk⟩) (by
          intro h; have := congrArg (fun q => Fin.val q.1) (Sum.inr_injective h)
          simp only [hgi] at this; omega)
        simp only [Adj, link, hgi] at hl
        rcases hl with ⟨-, hl⟩ | ⟨h, -⟩ | h | h
        · rw [hl, ih, ← (hgA _).1]
          exact (P_succ x y ⟨k, by omega⟩).symm
        · omega
        · omega
        · omega
    have hlast := hgB ⟨b - 1, by omega⟩ (by simp; omega)
    have hps := P_succ x y ⟨b - 1, by omega⟩
    change P x y (b - 1 + 1) = _ at hps
    have e : b - 1 + 1 = b := by omega
    rw [e] at hps
    rw [hs, ← (hgA _).1, ← hps, P_last] at hlast
    simpa using hlast
  · intro hodd
    let f : Fin b → Q b c := fun i => (i, P x y i.val, blk x i)
    have finj : Function.Injective f := fun i j h => congrArg Prod.fst h
    refine ⟨(Finset.univ : Finset Bool).disjSum (Finset.univ.map ⟨f, finj⟩), ?_, ?_⟩
    · rw [Finset.card_disjSum]; simp; omega
    · have hA : ∀ i, aok x (f i) := by
        intro i
        refine ⟨rfl, fun h0 => ?_⟩
        show P x y i.val = false
        rw [h0, P_zero]
      have hE : ∀ i, eok y (f i) := by
        intro i hl
        show xor (P x y i.val) (par (blk x i) (blk y i)) = true
        rw [← P_succ, hl, P_last]; simpa using hodd
      intro p hp q hq hpq
      rcases p with a | p <;> rcases q with a' | q
      · exact fun h => hpq (congrArg _ h)
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hq
        obtain ⟨i, -, rfl⟩ := hq
        cases a
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp
        obtain ⟨i, -, rfl⟩ := hp
        cases a'
        · exact hA i
        · exact hE i
      · rw [Finset.inr_mem_disjSum, Finset.mem_map] at hp hq
        obtain ⟨i, -, rfl⟩ := hp
        obtain ⟨j, -, rfl⟩ := hq
        have hij : i.val ≠ j.val := fun h => hpq (by rw [Fin.ext h])
        show link y (f i) (f j)
        unfold link
        simp only [f]
        rcases Nat.lt_trichotomy (j.val) (i.val + 1) with h | h | h
        · rcases Nat.lt_trichotomy (i.val) (j.val + 1) with h' | h' | h'
          · omega
          · refine Or.inr (Or.inl ⟨h', ?_⟩)
            rw [h']; exact P_succ x y j
          · omega
        · refine Or.inl ⟨h, ?_⟩
          rw [h]; exact P_succ x y i
        · omega

end core


theorem gadget : (
  ∀ b c : ℕ, 1 ≤ b → 1 ≤ c → ∃ e : (Fin (b * c) → Bool) → (Fin (b * c) → Bool) → List Bool,
    (∀ (x y : Fin (b * c) → Bool), (e x y).length = Nat.choose (2 + b * 2 ^ (c + 1)) 2) ∧
    (∀ p : ℕ, (∀ (x x' y : Fin (b * c) → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ (x y y' : Fin (b * c) → Bool), (e x y).getD p false = (e x y').getD p false)) ∧
    ∀ (x y : Fin (b * c) → Bool),
      ((∃ S : Finset (Fin (2 + b * 2 ^ (c + 1))), S.card = b + 2 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
        Odd (Finset.univ.filter (fun i : Fin (b * c) => x i = true ∧ y i = true)).card)
  ) := by
  intro b c hb _
  let σ : Fin (2 + b * 2 ^ (c + 1)) ≃ V b c := (Fintype.equivFinOfCardEq (card_V b c)).symm
  refine ⟨enc σ, fun x y => enc_length σ x y, enc_indep σ, fun x y => ?_⟩
  rw [clique_transfer σ x y (b + 2)]
  exact core x y (by omega)

end PEqualNP.Outside.L_clb_834_aux.G

namespace PEqualNP.Outside.L_clb_834_aux.K
open PEqualNP.CircuitLowerBounds
abbrev B (m : ℕ) := Fin m → Bool
def hits {m : ℕ} (x y : B m) := (Finset.univ.filter (fun i => x i = true ∧ y i = true)).card
def sgn {m : ℕ} (x y : B m) : ℤ := if Odd (hits x y) then -1 else 1
def cons {m : ℕ} (b : Bool) (x : B m) : B (m+1) := Fin.cons b x
theorem hits_cons {m : ℕ} (a b : Bool) (x y : B m) :
    hits (cons a x) (cons b y) = (if a = true ∧ b = true then 1 else 0) + hits x y := by
  unfold hits
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  rfl
theorem sgn_cons {m : ℕ} (a b : Bool) (x y : B m) :
    sgn (cons a x) (cons b y) = (if a = true ∧ b = true then -1 else 1) * sgn x y := by
  simp only [sgn, hits_cons, Nat.odd_iff]
  split_ifs <;> omega
theorem split_sum {m : ℕ} (f : B (m+1) → ℤ) :
    ∑ x, f x = (∑ x : B m, f (cons true x)) + ∑ x : B m, f (cons false x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl
def coeff {m : ℕ} (f : B m → ℤ) (x : B m) := ∑ y, sgn x y * f y
theorem coeff_cons {m : ℕ} (f : B (m+1) → ℤ) (a : Bool) (x : B m) :
    coeff f (cons a x) = (if a then -1 else 1) * coeff (fun y => f (cons true y)) x +
      coeff (fun y => f (cons false y)) x := by
  unfold coeff
  rw [split_sum]
  cases a <;> simp [sgn_cons]
theorem energy {m : ℕ} (f : B m → ℤ) :
    ∑ x, (coeff f x)^2 = (2 : ℤ)^m * ∑ y, (f y)^2 := by
  induction m with
  | zero => simp [coeff, sgn, hits]
  | succ m ih =>
    rw [split_sum, split_sum (fun y => (f y)^2), ← Finset.sum_add_distrib]
    simp only [coeff_cons, ↓reduceIte, neg_mul, one_mul]
    calc
      _ = ∑ x : B m, (2 * (coeff (fun y => f (cons true y)) x)^2 +
          2 * (coeff (fun y => f (cons false y)) x)^2) := by
            apply Finset.sum_congr rfl
            intro i _
            simp; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih, ih]; ring
def bit (v : Bool) : ℤ := if v then 1 else 0
theorem bound {m k r : ℕ} (a : Fin k → B (m+1) → Fin r)
    (v : Fin k → Fin r → B (m+1) → Bool) (t : ℤ)
    (h : ∀ x y, t ≤ ∑ i, bit (v i (a i x) y) ↔ Odd (hits x y)) :
    2 ^ m ≤ k^2 * r := by
  classical
  let d := (2 : ℤ)^m
  let f (i : Fin k) (z : Fin r) (y : B m) :=
    bit (v i z (cons true y)) - bit (v i z (cons false y))
  let q (i : Fin k) (x : B m) := coeff (f i (a i (cons true x))) x
  have lower (x : B m) : d ≤ ∑ i, q i x := by
    change d ≤ ∑ i, ∑ y, sgn x y * f i (a i (cons true x)) y
    rw [Finset.sum_comm]
    calc
      d = ∑ _ : B m, (1:ℤ) := by simp [d]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        rw [← Finset.mul_sum]
        simp only [f, Finset.sum_sub_distrib]
        have h₁ := h (cons true x) (cons true y)
        have h₂ := h (cons true x) (cons false y)
        simp [hits_cons, Nat.odd_iff] at h₁ h₂
        simp only [sgn, Nat.odd_iff]
        split_ifs <;> simp <;> omega
  have upper (i : Fin k) : ∑ x, (q i x)^2 ≤ r*d^2 := by
    calc
      _ ≤ ∑ x : B m, ∑ z : Fin r, (coeff (f i z) x)^2 := by
        apply Finset.sum_le_sum
        intro x _
        exact Finset.single_le_sum (f := fun z => (coeff (f i z) x)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (a i (cons true x)))
      _ = ∑ z : Fin r, d * ∑ y, (f i z y)^2 := by rw [Finset.sum_comm]; simp only [energy, d]
      _ ≤ ∑ _ : Fin r, d * ∑ _ : B m, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (by dsimp [d]; positivity)
        apply Finset.sum_le_sum
        intro y _
        dsimp [f, bit]
        split_ifs <;> decide
      _ = _ := by simp [d, sq]
  have cs (x : B m) : d^2 ≤ k * ∑ i, (q i x)^2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k => (1:ℤ)) (fun i => q i x)
    simp at hh
    exact le_trans (pow_le_pow_left₀ (by dsimp [d]; positivity) (lower x) 2) hh
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => cs x)
  rw [← Finset.mul_sum, Finset.sum_comm] at H
  have H' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => upper i)
  simp at H H'
  have hd : 0 < d := by dsimp [d]; positivity
  have hz : d ≤ (k:ℤ)^2 * r := by
    apply le_of_mul_le_mul_right (a := d^2) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left H' (Nat.cast_nonneg (α := ℤ) k)]
  dsimp [d] at hz
  exact_mod_cast hz

theorem s1_getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem s1_getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem s1_getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem s1_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

theorem s1_lt_of_getElem_some {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) :
    k < l.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

def s1_cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem s1_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl s1_cstep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem s1_foldl_stable (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl s1_cstep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (s1_cstep w g).length := by
      simp only [s1_cstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (s1_cstep w g) hlen]
    exact s1_getD_app_lt _ _ _ _ hi

theorem s1_wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl s1_cstep x := rfl

theorem s1_wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.size := by
  rw [s1_wires_eq, s1_foldl_len]; rfl

theorem s1_wires_input (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < x.length) :
    (C.wires x).getD j false = x.getD j false := by
  rw [s1_wires_eq]; exact s1_foldl_stable _ _ _ hj

theorem s1_wires_gate (C : Circuit) (x : List Bool) (k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun j => if j < x.length + k then (C.wires x).getD j false
        else false) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, C.gates = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < C.gates.length := s1_lt_of_getElem_some hg
    refine ⟨C.gates.take k, C.gates.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : C.gates[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k C.gates]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : C.wires x = l2.foldl s1_cstep (s1_cstep (l1.foldl s1_cstep x) g) := by
    rw [s1_wires_eq, hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl s1_cstep x).length = x.length + k := by rw [s1_foldl_len, hl1]
  have key : ∀ j, j < x.length + k → (C.wires x).getD j false = (l1.foldl s1_cstep x).getD j false := by
    intro j hj
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    exact s1_getD_app_lt _ _ _ _ (by omega)
  have hL : (C.wires x).getD (x.length + k) false =
      g.op.eval (g.inputs.map fun i => (l1.foldl s1_cstep x).getD i false) := by
    rw [hw, s1_foldl_stable _ _ _ (by simp only [s1_cstep, List.length_append, List.length_singleton, hW]; omega)]
    simp only [s1_cstep]
    rw [s1_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s1_getD_ge _ _ _ (by omega)

def Local {X : Type} (f : X → X → Bool) :=
  (∃ g : X → Bool, ∀ x y, f x y = g x) ∨ (∃ g : X → Bool, ∀ x y, f x y = g y)
def Code {X : Type} (r : ℕ) (f : X → X → Bool) :=
  ∃ a : X → Fin r, ∃ v : Fin r → X → Bool, ∀ x y, f x y = v (a x) y
theorem local_const {X : Type} (b : Bool) : Local (fun _ _ : X => b) :=
  Or.inl ⟨fun _ => b, fun _ _ => rfl⟩
theorem local_neg {X : Type} {f : X → X → Bool} (h : Local f) :
    Local (fun x y => !(f x y)) := by
  rcases h with ⟨g,hg⟩ | ⟨g,hg⟩
  · exact Or.inl ⟨fun x => !(g x), fun x y => congrArg Bool.not (hg x y)⟩
  · exact Or.inr ⟨fun y => !(g y), fun x y => congrArg Bool.not (hg x y)⟩
theorem local_code {X : Type} {W : ℕ} {f : X → X → Bool} (h : Local f) : Code (W+2) f := by
  rcases h with ⟨g,hg⟩ | ⟨g,hg⟩
  · refine ⟨fun x => ⟨(g x).toNat, by cases g x <;> simp⟩,
      fun z _ => decide (z.val = 1), ?_⟩
    intro x y
    change f x y = decide ((g x).toNat = 1)
    rw [hg]; cases g x <;> rfl
  · exact ⟨fun _ => 0, fun _ y => g y, hg⟩
theorem split_count {X : Type} (l : List ℕ) (f : ℕ → X → X → Bool)
    (h : ∀ i ∈ l, Local (f i)) :
    ∃ a b : X → ℕ, (∀ x, a x ≤ l.length) ∧ ∀ x y,
      (l.map (fun i => f i x y)).count true = a x + b y := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ _ => by simp⟩
  | cons j l ih =>
    obtain ⟨a,b,ha,hab⟩ := ih (fun i hi => h i (by simp [hi]))
    rcases h j (by simp) with ⟨g,hg⟩ | ⟨g,hg⟩
    · refine ⟨fun x => (g x).toNat + a x, b, ?_, ?_⟩
      · intro x; change (g x).toNat + a x ≤ l.length + 1; specialize ha x; cases g x <;> simp_all <;> omega
      · intro x y; simp only [List.map_cons, List.count_cons, hab, hg]
        cases g x <;> simp; omega
    · refine ⟨a, fun y => (g y).toNat + b y, fun x => by simpa using Nat.le_succ_of_le (ha x), ?_⟩
      intro x y; simp only [List.map_cons, List.count_cons, hab, hg]
      cases g y <;> simp; omega
theorem head_local {X : Type} (l : List ℕ) (f : ℕ → X → X → Bool)
    (h : ∀ i ∈ l, Local (f i)) :
    Local (fun x y => GateOp.not.eval (l.map fun i => f i x y)) := by
  cases l with
  | nil => exact local_const true
  | cons j l => exact local_neg (h j (by simp))
theorem and_iff (l : List Bool) : l.all id = true ↔ l.length ≤ l.count true := by
  have hh : l.length ≤ l.count true ↔ l.count true = l.length := by have := List.count_le_length (l := l) (a := true); omega
  rw [hh, List.count_eq_length]
  rw [List.all_eq_true]
  simp only [id_eq]
  constructor <;> intro h b hb <;> exact (h b hb).symm
theorem or_iff (l : List Bool) : l.any id = true ↔ 1 ≤ l.count true := by
  change _ ↔ 0 < _
  rw [List.count_pos_iff]
  simp
theorem gate_code {X : Type} {W : ℕ} (op : GateOp) (l : List ℕ) (f : ℕ → X → X → Bool)
    (h : ∀ i ∈ l, Local (f i)) (hl : l.length ≤ W) :
    Code (W+2) (fun x y => op.eval (l.map fun i => f i x y)) := by
  obtain ⟨a,b,ha,hab⟩ := split_count l f h
  let A (x : X) : Fin (W+2) := ⟨a x, by have := ha x; omega⟩
  cases op with
  | not => exact local_code (head_local l f h)
  | and =>
    refine ⟨A, fun z y => decide (l.length ≤ z.val + b y), fun x y => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [GateOp.eval, and_iff, List.length_map, hab, decide_eq_true_eq, A]
  | or =>
    refine ⟨A, fun z y => decide (1 ≤ z.val + b y), fun x y => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [GateOp.eval, or_iff, hab, decide_eq_true_eq, A]
  | maj => exact ⟨A, fun z y => decide (l.length ≤ 2*(z.val+b y)), fun x y => by simp [GateOp.eval,hab,A]⟩
  | mod k => exact ⟨A, fun z y => decide ((z.val+b y)%k=0), fun x y => by simp [GateOp.eval,hab,A]⟩
theorem count_sum (l : List ℕ) (f : ℕ → Bool) :
    ((l.map f).count true : ℤ) = ∑ i : Fin l.length, bit (f l[i]) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    change _ = ∑ i : Fin (l.length + 1), bit (f (j :: l)[i])
    rw [Fin.sum_univ_succ]
    change _ = bit (f j) + ∑ i : Fin l.length, bit (f l[i])
    rw [← ih, List.map_cons, List.count_cons]
    cases f j <;> simp [bit, add_comm]
theorem threshold (op : GateOp) (k : ℕ)
    (h : op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp)) :
    ∃ t : ℤ, ∀ l : List Bool, l.length = k →
      (t ≤ (l.count true : ℤ) ↔ op.eval l = true) := by
  rcases h with ha | ha | ha
  · subst op; exact ⟨k, fun l hl => by rw [GateOp.eval, and_iff, ← hl]; exact_mod_cast Iff.rfl⟩
  · subst op; exact ⟨1, fun l _ => by rw [GateOp.eval, or_iff]; omega⟩
  · change op = GateOp.maj at ha
    subst op; exact ⟨((k+1)/2 : ℕ), fun l hl => by simp only [GateOp.eval, decide_eq_true_eq]; omega⟩
theorem nonlocal_ip {m : ℕ} (f : B (m+1) → B (m+1) → Bool)
    (h : ∀ x y, f x y = true ↔ Odd (hits x y)) : ¬ Local f := by
  let q : B m := fun _ => false
  have hq : hits q q = 0 := by simp [hits, q]
  have H (a b : Bool) := h (cons a q) (cons b q)
  simp only [hits_cons, hq, Nat.add_zero] at H
  rintro (⟨g,hg⟩ | ⟨g,hg⟩)
  · have h₁ := H true true; have h₂ := H true false
    simp [hg] at h₁ h₂
    simp [h₁] at h₂
  · have h₁ := H true true; have h₂ := H false true
    simp [hg] at h₁ h₂
    simp [h₁] at h₂

def gstep {α : Type} (E : Gate → List α → α) (d : α) (w : List α) (g : Gate) : List α :=
  w ++ [E g (g.inputs.map fun i => w.getD i d)]

theorem gfold_len {α : Type} (E : Gate → List α → α) (d : α) (gs : List Gate) (w : List α) :
    (gs.foldl (gstep E d) w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [gstep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem gfold_stable {α : Type} (E : Gate → List α → α) (d : α) (gs : List Gate) (w : List α)
    (i : ℕ) (hi : i < w.length) :
    (gs.foldl (gstep E d) w).getD i d = w.getD i d := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlen : i < (gstep E d w g).length := by
      simp only [gstep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [List.foldl_cons, ih (gstep E d w g) hlen]
    exact s1_getD_app_lt _ _ _ _ hi

theorem gfold_gate {α : Type} (E : Gate → List α → α) (d : α) (gs : List Gate) (x : List α)
    (k : ℕ) (g : Gate) (hg : gs[k]? = some g) :
    (gs.foldl (gstep E d) x).getD (x.length + k) d =
      E g (g.inputs.map fun j => if j < x.length + k then (gs.foldl (gstep E d) x).getD j d
        else d) := by
  obtain ⟨l1, l2, hl, hl1⟩ : ∃ l1 l2 : List Gate, gs = l1 ++ g :: l2 ∧ l1.length = k := by
    have hk : k < gs.length := s1_lt_of_getElem_some hg
    refine ⟨gs.take k, gs.drop (k + 1), ?_, by simp only [List.length_take]; omega⟩
    have h1 : gs[k] = g := by
      rw [List.getElem?_eq_getElem hk] at hg; exact Option.some.inj hg
    conv_lhs => rw [← List.take_append_drop k gs]
    rw [List.drop_eq_getElem_cons hk, h1]
  have hw : gs.foldl (gstep E d) x =
      l2.foldl (gstep E d) (gstep E d (l1.foldl (gstep E d) x) g) := by
    rw [hl, List.foldl_append, List.foldl_cons]
  have hW : (l1.foldl (gstep E d) x).length = x.length + k := by rw [gfold_len, hl1]
  have hS : x.length + k < (gstep E d (l1.foldl (gstep E d) x) g).length := by
    simp only [gstep, List.length_append, List.length_singleton, hW]; omega
  have key : ∀ j, j < x.length + k →
      (gs.foldl (gstep E d) x).getD j d = (l1.foldl (gstep E d) x).getD j d := by
    intro j hj
    rw [hw, gfold_stable _ _ _ _ _ (by omega)]
    exact s1_getD_app_lt _ _ _ _ (by omega)
  have hL : (gs.foldl (gstep E d) x).getD (x.length + k) d =
      E g (g.inputs.map fun i => (l1.foldl (gstep E d) x).getD i d) := by
    rw [hw, gfold_stable _ _ _ _ _ hS]
    simp only [gstep]
    rw [s1_getD_app_right _ _ _ _ (by omega), hW, Nat.sub_self, List.getD_cons_zero]
  rw [hL]
  congr 1
  apply List.map_congr_left
  intro j _
  split_ifs with h
  · exact (key j h).symm
  · exact s1_getD_ge _ _ _ (by omega)

theorem depths_eq (C : Circuit) (N : ℕ) :
    C.depths N = C.gates.foldl (gstep (fun _ l => l.foldr max 0 + 1) 0) (List.replicate N 0) :=
  rfl

theorem dep_gate (C : Circuit) (N k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    (C.depths N).getD (N + k) 0 =
      (g.inputs.map fun j => if j < N + k then (C.depths N).getD j 0 else 0).foldr max 0 + 1 := by
  have h := gfold_gate (fun _ l => l.foldr max 0 + 1) 0 C.gates (List.replicate N 0) k g hg
  rw [List.length_replicate] at h
  rw [depths_eq]
  exact h

theorem le_foldr_max (l : List ℕ) (a : ℕ) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

theorem dep_in (C : Circuit) (N k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) (p : ℕ)
    (hp : p ∈ g.inputs) :
    (if p < N + k then (C.depths N).getD p 0 else 0) + 1 ≤ (C.depths N).getD (N + k) 0 := by
  rw [dep_gate C N k g hg]
  have hm : (if p < N + k then (C.depths N).getD p 0 else 0) ∈
      g.inputs.map (fun j => if j < N + k then (C.depths N).getD j 0 else 0) :=
    List.mem_map.2 ⟨p, hp, rfl⟩
  have := le_foldr_max _ _ hm
  omega

theorem dep_pos (C : Circuit) (N k : ℕ) (g : Gate) (hg : C.gates[k]? = some g) :
    1 ≤ (C.depths N).getD (N + k) 0 := by
  rw [dep_gate C N k g hg]
  omega

def enc {m : ℕ} (x y : B m) : List Bool := List.ofFn x ++ List.ofFn y

theorem enc_len {m : ℕ} (x y : B m) : (enc x y).length = m + m := by
  simp only [enc, List.length_append, List.length_ofFn]

theorem enc_left {m : ℕ} (x y : B m) (i : Fin m) : (enc x y).getD i false = x i := by
  rw [enc, s1_getD_app_lt _ _ _ _ (by rw [List.length_ofFn]; exact i.2), s1_getD_ofFn,
    dif_pos i.2]

theorem enc_right {m : ℕ} (x y : B m) (i : Fin m) : (enc x y).getD (i + m) false = y i := by
  rw [enc, s1_getD_app_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
    Nat.add_sub_cancel, s1_getD_ofFn, dif_pos i.2]

theorem range_filter (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases h : p n <;> simp [h]

theorem ip_count {m : ℕ} (x y : B m) :
    ((List.range m).filter
      (fun i => (enc x y).getD i false && (enc x y).getD (i + m) false)).length = hits x y := by
  rw [range_filter, Finset.sum_range, hits, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [enc_left, enc_right]
  cases x i <;> cases y i <;> simp


theorem core (m N s : ℕ) (C : Circuit) (e : B m → B m → List Bool) (hm : 1 ≤ m)
    (hlen : ∀ x y, (e x y).length = N)
    (hloc : ∀ p : ℕ, (∀ x x' y, (e x y).getD p false = (e x' y).getD p false) ∨
      (∀ x y y', (e x y).getD p false = (e x y').getD p false))
    (hs : C.size ≤ s)
    (hg : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not, GateOp.maj} : Set GateOp) ∧
      g.inputs.length ≤ s)
    (hd : C.depth N ≤ 2)
    (hW0 : ∀ x y, C.eval (e x y) = true ↔
      Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card) :
    2 ^ m ≤ 16 * s ^ 2 * (s + 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let wire (i : ℕ) (x y : B (m+1)) := (C.wires (e x y)).getD i false
  let rd (j i : ℕ) (x y : B (m+1)) := if i < N + j then wire i x y else false
  have wg {j : ℕ} {g : Gate} (hj : C.gates[j]? = some g) (x y : B (m+1)) :
      wire (N + j) x y = g.op.eval (g.inputs.map fun i => rd j i x y) := by
    simpa only [wire, rd, hlen] using s1_wires_gate C (e x y) j g hj
  have wi {i : ℕ} (hi : i < N) : Local (wire i) := by
    have E (x y : B (m+1)) : wire i x y = (e x y).getD i false :=
      s1_wires_input _ _ _ (by rw [hlen]; exact hi)
    rcases hloc i with h | h
    · exact Or.inr ⟨fun y => (e (fun _ => false) y).getD i false, fun x y => by rw [E]; exact h x _ y⟩
    · exact Or.inl ⟨fun x => (e x (fun _ => false)).getD i false, fun x y => by rw [E]; exact h x y _⟩
  have wfar {i : ℕ} (hi : N + C.size ≤ i) : wire i = fun _ _ => false := by
    funext x y
    apply s1_getD_ge
    rw [s1_wires_len, hlen]
    omega
  have L0 {i : ℕ} (h : (C.depths N).getD i 0 = 0) : Local (wire i) := by
    by_cases hi : i < N
    · exact wi hi
    by_cases hi' : i < N + C.size
    · exfalso
      have hz : i - N < C.gates.length := by
        simp only [Circuit.size] at hi'; omega
      have hp := dep_pos C N (i - N) _ (List.getElem?_eq_getElem hz)
      rw [show N + (i - N) = i by omega] at hp
      omega
    · rw [wfar (by omega)]
      exact local_const false
  have C1 {i : ℕ} (h : (C.depths N).getD i 0 ≤ 1) : Code (s + 2) (wire i) := by
    by_cases hi : i < N
    · exact local_code (wi hi)
    by_cases hi' : i < N + C.size
    · have hz : i - N < C.gates.length := by
        simp only [Circuit.size] at hi'; omega
      have iz : N + (i - N) = i := by omega
      have hu := List.getElem?_eq_getElem hz
      have hum := hg _ (List.getElem_mem hz)
      generalize C.gates[i - N] = u at hu hum
      generalize i - N = z at hz iz hu
      subst iz
      rw [show wire (N + z) = _ from funext fun x => funext fun y => wg hu x y]
      apply gate_code _ _ _ _ hum.2
      intro p hp
      have hdp := dep_in C N z u hu p hp
      by_cases pp : p < N + z
      · rw [if_pos pp] at hdp
        simpa only [rd, if_pos pp] using L0 (i := p) (by omega)
      · simpa only [rd, if_neg pp] using (local_const (X := B (m+1)) false)
    · rw [wfar (by omega)]
      exact local_code (local_const false)
  have hW (x y : B (m+1)) : wire C.output x y = true ↔ Odd (hits x y) := hW0 x y
  have H := nonlocal_ip (wire C.output) hW
  have hd' : (C.depths N).getD C.output 0 ≤ 2 := hd
  by_cases ho : C.output < N
  · exact (H (wi ho)).elim
  by_cases ho' : C.output < N + C.size
  · have hjl : C.output - N < C.gates.length := by
      simp only [Circuit.size] at ho'; omega
    have hs1 : 1 ≤ s := by
      simp only [Circuit.size] at hs; omega
    have hj : N + (C.output - N) = C.output := by omega
    have he := List.getElem?_eq_getElem hjl
    have hgm := hg _ (List.getElem_mem hjl)
    generalize C.gates[C.output - N] = g at he hgm
    generalize C.output - N = j at hjl hj he
    obtain ⟨hop, hF⟩ := hgm
    have hD : (C.depths N).getD (N + j) 0 ≤ 2 := by rw [hj]; exact hd'
    have HC (p : ℕ) (hp : p ∈ g.inputs) : Code (s + 2) (rd j p) := by
      have hdp := dep_in C N j g he p hp
      by_cases pp : p < N + j
      · rw [if_pos pp] at hdp
        simpa only [rd, if_pos pp] using C1 (i := p) (by omega)
      · simpa only [rd, if_neg pp] using
          (local_code (W := s) (local_const (X := B (m+1)) false))
    have fin2 : 2 * (s ^ 2 * (s + 2)) ≤ 16 * s ^ 2 * (s + 1) := by
      have h2 : 2 * (s + 2) ≤ 16 * (s + 1) := by omega
      calc 2 * (s ^ 2 * (s + 2)) = s ^ 2 * (2 * (s + 2)) := by ring
        _ ≤ s ^ 2 * (16 * (s + 1)) := Nat.mul_le_mul_left _ h2
        _ = 16 * s ^ 2 * (s + 1) := by ring
    have hsq : s ^ 2 * (s + 2) ≥ s + 2 := by
      have : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ hs1
      calc s + 2 = 1 * (s + 2) := by ring
        _ ≤ s ^ 2 * (s + 2) := Nat.mul_le_mul_right _ this
    have hop' : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not ∨ g.op = GateOp.maj := by
      simpa using hop
    rcases hop' with h | h | h | h
    rotate_left 2
    ·
      rcases hq : g.inputs with _ | ⟨p, ps⟩
      · exfalso
        apply H
        have E : wire C.output = fun _ _ => true := by
          funext x y
          rw [← hj, wg he, h, hq]
          rfl
        rw [E]
        exact local_const true
      · obtain ⟨a, v, hv⟩ := HC p (by rw [hq]; exact List.mem_cons_self ..)
        have hb := bound (k := 1) (r := s + 2) (fun _ => a) (fun _ z y => !(v z y)) 1 (by
          intro x y
          rw [Fin.sum_univ_one, ← hW x y, ← hj, wg he, h, hq]
          simp only [List.map_cons, GateOp.eval, List.headD_cons, hv]
          cases v (a x) y <;> simp [bit])
        rw [one_pow, one_mul] at hb
        calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          _ ≤ 2 * (s ^ 2 * (s + 2)) := by linarith
          _ ≤ _ := fin2
    all_goals
      have hop3 : g.op ∈ ({GateOp.and, GateOp.or, GateOp.maj} : Set GateOp) := by
        rw [h]; simp
      have HC' (i : Fin g.inputs.length) : Code (s + 2) (rd j g.inputs[i]) :=
        HC _ (List.getElem_mem _)
      choose a v hv using HC'
      obtain ⟨t, ht⟩ := threshold _ g.inputs.length hop3
      have hb := bound a v t (by
        intro x y
        simp only [← hv]
        rw [← count_sum g.inputs (fun i => rd j i x y)]
        rw [ht _ (by simp), ← wg he, hj]
        exact hW x y)
      have h1 : g.inputs.length ^ 2 * (s + 2) ≤ s ^ 2 * (s + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hF 2)
      calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        _ ≤ 2 * (s ^ 2 * (s + 2)) := by linarith
        _ ≤ _ := fin2
  · exfalso
    apply H
    rw [wfar (by omega)]
    exact local_const false

end PEqualNP.Outside.L_clb_834_aux.K

namespace PEqualNP.Outside.L_clb_834_aux.P

open PEqualNP.Outside.L_clb_834_aux.G

def fb (u n0 : ℕ) (L0 : List Bool) (i j : ℕ) : Bool :=
  if i < u then true else if j < u + n0 then L0.getD ((j - u) * (j - u - 1) / 2 + (i - u)) false
  else false

def padL (n u n0 : ℕ) (L0 : List Bool) : List Bool :=
  List.ofFn (fun p : Fin (n.choose 2) => decide (∃ ij : Fin n × Fin n, (ij.1 : ℕ) < ij.2 ∧
    (ij.2 : ℕ) * ((ij.2 : ℕ) - 1) / 2 + (ij.1 : ℕ) = p ∧ fb u n0 L0 ij.1 ij.2 = true))

lemma padL_len (n u n0 : ℕ) (L0 : List Bool) : (padL n u n0 L0).length = n.choose 2 := by
  simp [padL]

lemma padL_get (n u n0 : ℕ) (L0 : List Bool) (i j : ℕ) (hij : i < j) (hj : j < n) :
    (padL n u n0 L0).getD (j * (j - 1) / 2 + i) false = fb u n0 L0 i j := by
  have hp : j * (j - 1) / 2 + i < n.choose 2 := by
    rw [Nat.choose_two_right]; exact tri_lt hij hj
  rw [List.getD_eq_getElem _ _ (by rw [padL_len]; exact hp)]
  simp only [padL, List.getElem_ofFn]
  cases hf : fb u n0 L0 i j
  · rw [decide_eq_false_iff_not]
    rintro ⟨⟨a, b⟩, hab, he, hfb⟩
    simp only at hab he
    obtain ⟨h1, h2⟩ := tri_inj hab hij he
    rw [h1, h2, hf] at hfb
    exact Bool.false_ne_true hfb
  · rw [decide_eq_true_iff]
    exact ⟨(⟨i, by omega⟩, ⟨j, hj⟩), hij, rfl, hf⟩

lemma padL_none (n u n0 : ℕ) (L0 : List Bool) (p : ℕ)
    (h : ¬ ∃ i j : ℕ, i < j ∧ j < n ∧ j * (j - 1) / 2 + i = p) :
    (padL n u n0 L0).getD p false = false := by
  by_cases hp : p < (padL n u n0 L0).length
  · rw [List.getD_eq_getElem _ _ hp]
    simp only [padL, List.getElem_ofFn]
    rw [decide_eq_false_iff_not]
    rintro ⟨⟨a, b⟩, hab, he, _⟩
    exact h ⟨a, b, hab, b.2, he⟩
  · exact List.getD_eq_default _ _ (by omega)

lemma pad_loc {X : Type} (n u n0 : ℕ) (e0 : X → X → List Bool)
    (hloc0 : ∀ p : ℕ, (∀ x x' y, (e0 x y).getD p false = (e0 x' y).getD p false) ∨
      (∀ x y y', (e0 x y).getD p false = (e0 x y').getD p false)) (p : ℕ) :
    (∀ x x' y, (padL n u n0 (e0 x y)).getD p false = (padL n u n0 (e0 x' y)).getD p false) ∨
      (∀ x y y', (padL n u n0 (e0 x y)).getD p false = (padL n u n0 (e0 x y')).getD p false) := by
  by_cases h : ∃ i j : ℕ, i < j ∧ j < n ∧ j * (j - 1) / 2 + i = p
  · obtain ⟨i, j, hij, hj, rfl⟩ := h
    simp only [padL_get n u n0 _ i j hij hj, fb]
    by_cases hi : i < u
    · left; intros; simp [hi]
    by_cases hj' : j < u + n0
    · simp only [hi, hj', if_false, if_true]
      exact hloc0 _
    · left; intros; simp [hi, hj']
  · left; intros
    rw [padL_none _ _ _ _ _ h, padL_none _ _ _ _ _ h]

lemma pad_clique (n u n0 k : ℕ) (hn : n0 + u ≤ n) (hk : 2 ≤ k) (L0 : List Bool) :
    (∃ S : Finset (Fin n), S.card = k + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (padL n u n0 L0).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      (∃ S : Finset (Fin n0), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        L0.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
  classical
  constructor
  · rintro ⟨S, hc, hS⟩
    let T := S.filter (fun i : Fin n => u ≤ (i : ℕ))
    have hlow : (S.filter (fun i : Fin n => ¬ u ≤ (i : ℕ))).card ≤ u := by
      calc (S.filter (fun i : Fin n => ¬ u ≤ (i : ℕ))).card
          = ((S.filter (fun i : Fin n => ¬ u ≤ (i : ℕ))).map Fin.valEmbedding).card := (Finset.card_map _).symm
        _ ≤ (Finset.range u).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_map] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          rw [Finset.mem_filter] at hb
          rw [Finset.mem_range]
          simp only [Fin.valEmbedding_apply]
          omega
        _ = u := Finset.card_range u
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i : Fin n => u ≤ (i : ℕ))
    have hTc : k ≤ T.card := by simp only [T]; omega
    have hT : ∀ t ∈ T, (t : ℕ) < u + n0 := by
      intro t ht
      by_contra hbig
      obtain ⟨t', ht', hne⟩ := Finset.exists_mem_ne (show 1 < T.card by omega) t
      simp only [T, Finset.mem_filter] at ht ht'
      have hne' : (t' : ℕ) ≠ t := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · have := hS t' ht'.1 t ht.1 h
        rw [padL_get _ _ _ _ _ _ h t.2] at this
        simp [fb, show ¬ (t' : ℕ) < u by omega, show ¬ (t : ℕ) < u + n0 by omega] at this
      · have := hS t ht.1 t' ht'.1 h
        rw [padL_get _ _ _ _ _ _ h t'.2] at this
        simp [fb, show ¬ (t : ℕ) < u by omega, show ¬ (t' : ℕ) < u + n0 by omega] at this
    obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq hTc
    have hmem : ∀ t ∈ T', t ∈ S ∧ u ≤ (t : ℕ) ∧ (t : ℕ) < u + n0 := by
      intro t ht
      have h1 := hT'T ht
      have h2 := hT t h1
      simp only [T, Finset.mem_filter] at h1
      exact ⟨h1.1, h1.2, h2⟩
    refine ⟨Finset.univ.filter (fun a : Fin n0 => ∃ t ∈ T', (t : ℕ) = a + u), ?_, ?_⟩
    · rw [← hT'c]; symm
      apply Finset.card_bij (fun (t : Fin n) ht => (⟨(t : ℕ) - u, by have := hmem t ht; omega⟩ : Fin n0))
      · intro t ht
        have := hmem t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨t, ht, by show (t : ℕ) = (t : ℕ) - u + u; omega⟩
      · intro a ha b hb h
        have := hmem a ha; have := hmem b hb
        simp only [Fin.mk.injEq] at h
        exact Fin.ext (by omega)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨t, ht, h⟩ := ha
        have := hmem t ht
        exact ⟨t, ht, Fin.ext (by show (t : ℕ) - u = a; omega)⟩
    · intro a ha a' ha' hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨t, ht, hta⟩ := ha
      obtain ⟨t', ht', hta'⟩ := ha'
      have m1 := hmem t ht; have m2 := hmem t' ht'
      have := hS t m1.1 t' m2.1 (by omega)
      rw [padL_get _ _ _ _ _ _ (by omega) t'.2] at this
      simp only [fb] at this
      rw [if_neg (by omega), if_pos (by omega)] at this
      rw [show (t' : ℕ) - u = a' by omega, show (t : ℕ) - u = a by omega] at this
      exact this
  · rintro ⟨S0, hc, hS0⟩
    let A : Finset ℕ := Finset.range u ∪ S0.image (fun a : Fin n0 => (a : ℕ) + u)
    have hA : ∀ a ∈ A, a < n := by
      intro a ha
      simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_image] at ha
      rcases ha with h | ⟨b, _, rfl⟩
      · omega
      · have := b.2; omega
    refine ⟨A.attachFin hA, ?_, ?_⟩
    · rw [Finset.card_attachFin, Finset.card_union_of_disjoint, Finset.card_range,
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h)), hc]
      · ring
      · rw [Finset.disjoint_left]
        intro a h1 h2
        simp only [Finset.mem_range, Finset.mem_image] at h1 h2
        obtain ⟨b, _, rfl⟩ := h2
        omega
    · intro i hi j hj hij
      rw [Finset.mem_attachFin] at hi hj
      rw [padL_get _ _ _ _ _ _ hij j.2]
      simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_image] at hi hj
      unfold fb
      by_cases hiu : (i : ℕ) < u
      · rw [if_pos hiu]
      rw [if_neg hiu]
      rcases hi with hi | ⟨a, ha, hai⟩
      · exact absurd hi hiu
      rcases hj with hj | ⟨a', ha', haj⟩
      · omega
      have := a'.2
      rw [if_pos (by omega), show (j : ℕ) - u = a' by omega, show (i : ℕ) - u = a by omega]
      exact hS0 a ha a' ha' (by omega)

end PEqualNP.Outside.L_clb_834_aux.P

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_clb_834 : ∀ (b c u n s : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 1 ≤ b → 1 ≤ c →
  2 + b * 2 ^ (c + 1) + u ≤ n →
  C.size ≤ s →
  (∀ g ∈ C.gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not, PEqualNP.CircuitLowerBounds.GateOp.maj} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
    g.inputs.length ≤ s) →
  C.depth (n.choose 2) ≤ 2 →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval x = true ↔
      ∃ S : Finset (Fin n), S.card = b + 2 + u ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  2 ^ (b * c) ≤ 16 * s ^ 2 * (s + 1) := by
  intro b c u n s C hb hc hn hs hg hd hC
  obtain ⟨e0, _, hloc0, hcl0⟩ := PEqualNP.Outside.L_clb_834_aux.G.gadget b c hb hc
  refine PEqualNP.Outside.L_clb_834_aux.K.core (b * c) (n.choose 2) s C
    (fun x y => PEqualNP.Outside.L_clb_834_aux.P.padL n u (2 + b * 2 ^ (c + 1)) (e0 x y))
    (Nat.mul_pos hb hc) (fun x y => PEqualNP.Outside.L_clb_834_aux.P.padL_len _ _ _ _)
    (PEqualNP.Outside.L_clb_834_aux.P.pad_loc n u _ e0 hloc0) hs hg hd ?_
  intro x y
  rw [hC _ (PEqualNP.Outside.L_clb_834_aux.P.padL_len _ _ _ _), ← hcl0 x y]
  exact PEqualNP.Outside.L_clb_834_aux.P.pad_clique n u _ (b + 2) hn (by omega) _
