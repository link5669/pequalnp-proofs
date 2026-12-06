import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_6520_aux

-- live wire lemmas copied from the merged file L_meta_1603.lean
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.CarriedProduct PEqualNP.EdgeOwnership

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_stepWire_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_stepWire_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge_length (w : List Bool) (i : ℕ) (hi : w.length ≤ i) :
    w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma wires_length (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    (C.wires (List.ofFn x)).length = n + C.gates.length := by
  rw [wires_eq_foldl, foldl_stepWire_length, List.length_ofFn]

lemma split_gates (gs : List Gate) (j : ℕ) (hj : j < gs.length) :
    ∃ (pre post : List Gate) (gj : Gate),
      gs = pre ++ gj :: post ∧ pre.length = j ∧ gs[j]'hj = gj := by
  refine ⟨gs.take j, gs.drop (j + 1), gs[j]'hj, ?_, by simp; omega, rfl⟩
  rw [List.cons_getElem_drop_succ, List.take_append_drop]


def W (n : ℕ) (C : Circuit) (x : Fin n → Bool) (u : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD u false

lemma gateAt_eq (C : Circuit) (k : ℕ) (hk : k < C.gates.length) : gateAt C k = C.gates[k] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hk]

lemma W_gate (n : ℕ) (C : Circuit) (x : Fin n → Bool) (k : ℕ) (hk : k < C.gates.length) :
    W n C x (n + k) = (gateAt C k).op.eval ((gateAt C k).inputs.map fun i =>
      if i < n + k then W n C x i else false) := by
  obtain ⟨pre, post, gj, hgs, hpre_len, hgj⟩ := split_gates C.gates k hk
  have hga : gateAt C k = gj := by rw [gateAt_eq C k hk]; exact hgj
  rw [hga]
  let w0 := pre.foldl stepWire (List.ofFn x)
  have hw0_len : w0.length = n + k := by
    simp [w0, foldl_stepWire_length, hpre_len]
  have hCj : W n C x (n + k) = gj.op.eval (gj.inputs.map fun i => w0.getD i false) := by
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append, List.foldl_cons]
    rw [foldl_stepWire_getD_lt post (stepWire w0 gj) (n + k) (by simp [stepWire]; omega)]
    simp [stepWire, List.getD_eq_getElem?_getD, hw0_len]
  rw [hCj]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  by_cases hi : i < n + k
  · simp only [hi, ↓reduceIte]
    simp only [W]
    rw [wires_eq_foldl, hgs, List.foldl_append]
    exact (foldl_stepWire_getD_lt (gj :: post) w0 i (by omega)).symm
  · simp only [hi, ↓reduceIte]
    exact getD_ge_length w0 i (by omega)

lemma W_input (n : ℕ) (C : Circuit) (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    W n C x u = x ⟨u, hu⟩ := by
  simp only [W]
  rw [wires_eq_foldl, foldl_stepWire_getD_lt C.gates (List.ofFn x) u (by simpa using hu)]
  simp [List.getD_eq_getElem?_getD, hu]


def F (n : ℕ) (C : Circuit) (vals : List Bool) (m : ℕ) (L : List ℕ) : List ℕ :=
  ((List.range m).reverse).foldl (liveStep n C vals) L

lemma F_zero (n : ℕ) (C : Circuit) (vals : List Bool) (L : List ℕ) :
    F n C vals 0 L = L := by
  simp [F]

lemma F_succ (n : ℕ) (C : Circuit) (vals : List Bool) (m : ℕ) (L : List ℕ) :
    F n C vals (m + 1) L = F n C vals m (liveStep n C vals L m) := by
  simp [F, List.range_succ]

lemma step_sub (n : ℕ) (C : Circuit) (vals : List Bool) (L : List ℕ) (j w : ℕ) (hw : w ∈ L) :
    w ∈ liveStep n C vals L j := by
  unfold liveStep
  split_ifs
  · exact List.mem_append_left _ hw
  · exact hw

lemma step_mem (n : ℕ) (C : Circuit) (vals : List Bool) (L : List ℕ) (j w : ℕ)
    (h : w ∈ liveStep n C vals L j) :
    w ∈ L ∨ (n + j ∈ L ∧ w ∈ (gateAt C j).inputs ∧ w < n + j ∧ vals.getD w false = true) := by
  unfold liveStep at h
  split_ifs at h with hj
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Or.inr ⟨hj, h.1, h.2.1, h.2.2⟩
  · exact Or.inl h

lemma F_sub (n : ℕ) (C : Circuit) (vals : List Bool) :
    ∀ (m : ℕ) (L : List ℕ) (w : ℕ), w ∈ L → w ∈ F n C vals m L := by
  intro m
  induction m with
  | zero => intro L w hw; rw [F_zero]; exact hw
  | succ m ih => intro L w hw; rw [F_succ]; exact ih _ w (step_sub n C vals L m w hw)

lemma F_mem (n : ℕ) (C : Circuit) (vals : List Bool) :
    ∀ (m : ℕ) (L : List ℕ) (w : ℕ), w ∈ F n C vals m L → w ∈ L ∨ w < n + m := by
  intro m
  induction m with
  | zero => intro L w hw; rw [F_zero] at hw; exact Or.inl hw
  | succ m ih =>
    intro L w hw
    rw [F_succ] at hw
    rcases ih _ w hw with h | h
    · rcases step_mem n C vals L m w h with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

lemma F_true (n : ℕ) (C : Circuit) (vals : List Bool) :
    ∀ (m : ℕ) (L : List ℕ), (∀ w ∈ L, vals.getD w false = true) →
      ∀ w ∈ F n C vals m L, vals.getD w false = true := by
  intro m
  induction m with
  | zero => intro L hL w hw; rw [F_zero] at hw; exact hL w hw
  | succ m ih =>
    intro L hL w hw
    rw [F_succ] at hw
    refine ih _ ?_ w hw
    intro w2 hw2
    rcases step_mem n C vals L m w2 hw2 with h | h
    · exact hL w2 h
    · exact h.2.2.2

lemma F_back (n : ℕ) (C : Circuit) (vals : List Bool) :
    ∀ (m : ℕ) (L : List ℕ) (j : ℕ), j < m → n + j ∈ F n C vals m L →
      ∀ a ∈ (gateAt C j).inputs, a < n + j → vals.getD a false = true →
        a ∈ F n C vals m L := by
  intro m
  induction m with
  | zero => intro L j hj; omega
  | succ m ih =>
    intro L j hj hmem a ha hlt hv
    rw [F_succ] at hmem ⊢
    by_cases hjm : j < m
    · exact ih _ j hjm hmem a ha hlt hv
    · have hjeq : j = m := by omega
      subst hjeq
      have h1 : n + j ∈ liveStep n C vals L j := by
        rcases F_mem n C vals j _ _ hmem with h | h
        · exact h
        · omega
      have h2 : n + j ∈ L := by
        rcases step_mem n C vals L j _ h1 with h | h
        · exact h
        · exact h.1
      apply F_sub
      unfold liveStep
      rw [if_pos h2]
      refine List.mem_append_right _ ?_
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ha, hlt, hv⟩

lemma liveWires_eq (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    liveWires n C x = F n C (C.wires (List.ofFn x)) C.gates.length
      (if (C.wires (List.ofFn x)).getD C.output false then [C.output] else []) := rfl

lemma live_true (n : ℕ) (C : Circuit) (x : Fin n → Bool) (w : ℕ) (h : IsLive n C x w) :
    W n C x w = true := by
  unfold IsLive at h
  rw [liveWires_eq] at h
  refine F_true n C _ _ _ ?_ w h
  intro w2 hw2
  split_ifs at hw2 with hc
  · simp only [List.mem_singleton] at hw2
    rw [hw2]; exact hc
  · simp at hw2

lemma live_back (n : ℕ) (C : Circuit) (x : Fin n → Bool) (j : ℕ) (hj : j < C.gates.length)
    (h : IsLive n C x (n + j)) (a : ℕ) (ha : a ∈ (gateAt C j).inputs) (hlt : a < n + j)
    (hv : W n C x a = true) : IsLive n C x a := by
  unfold IsLive at h ⊢
  rw [liveWires_eq] at h ⊢
  exact F_back n C _ _ _ j hj h a ha hlt hv

lemma live_out (n : ℕ) (C : Circuit) (x : Fin n → Bool) (h : W n C x C.output = true) :
    IsLive n C x C.output := by
  unfold IsLive
  rw [liveWires_eq]
  apply F_sub
  unfold W at h
  rw [if_pos h]
  simp


-- evaluation toolkit
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def val {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ) : Bool :=
  (gs.foldl step (List.ofFn x)).getD i false

lemma fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_cons]
    simp only [step, List.length_append, List.length_cons, List.length_nil]
    omega

lemma val_nil {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    val [] x i = if h : i < n then x ⟨i, h⟩ else false := by
  unfold val
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

lemma val_snoc {n : ℕ} (gs : List Gate) (g : Gate) (x : Fin n → Bool) (i : ℕ) :
    val (gs ++ [g]) x i =
      if i = n + gs.length then g.op.eval (g.inputs.map fun j => val gs x j)
      else val gs x i := by
  unfold val
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, step]
  have hl : (gs.foldl step (List.ofFn x)).length = n + gs.length := by
    rw [fold_length]
    simp
  rcases lt_trichotomy i (n + gs.length) with h | h | h
  · rw [if_neg (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  · rw [if_pos h]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    simp [hl, h]
  · rw [if_neg (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

lemma val_ge {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ) (hi : n + gs.length ≤ i) :
    val gs x i = false := by
  unfold val
  have hl : (gs.foldl step (List.ofFn x)).length = n + gs.length := by
    rw [fold_length]
    simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

lemma val_lt {n : ℕ} (gs : List Gate) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    val gs x i = x ⟨i, hi⟩ := by
  induction gs using List.reverseRecOn with
  | nil =>
    rw [val_nil]
    simp [hi]
  | append_singleton gs g ih =>
    rw [val_snoc, if_neg (by omega)]
    exact ih


lemma eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f g : ℕ → Bool) (h : ∀ w ∈ l, f w = true → g w = true) :
    op.eval (l.map f) = true → op.eval (l.map g) = true := by
  rcases hop with rfl | rfl
  · intro h1
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at h1 ⊢
    rintro b ⟨w, hw, rfl⟩
    exact h w hw (h1 _ ⟨w, hw, rfl⟩)
  · intro h1
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at h1 ⊢
    obtain ⟨b, ⟨w, hw, rfl⟩, hb⟩ := h1
    exact ⟨_, ⟨w, hw, rfl⟩, h w hw hb⟩

def rank (D : Finset ℕ) (j : ℕ) : ℕ := ((List.range j).filter (fun i => decide (i ∈ D))).length

lemma rank_succ (D : Finset ℕ) (j : ℕ) :
    rank D (j + 1) = rank D j + (if j ∈ D then 1 else 0) := by
  unfold rank
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : j ∈ D <;> simp [h]

lemma rank_mono (D : Finset ℕ) {a b : ℕ} (h : a ≤ b) : rank D a ≤ rank D b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [rank_succ]
    omega

lemma rank_lt (D : Finset ℕ) {a b : ℕ} (ha : a ∈ D) (h : a < b) : rank D a < rank D b := by
  have h1 := rank_succ D a
  rw [if_pos ha] at h1
  have h2 : rank D (a + 1) ≤ rank D b := rank_mono D h
  omega

lemma rank_le (D : Finset ℕ) (j : ℕ) : rank D j ≤ j := by
  unfold rank
  exact (List.length_filter_le _ _).trans (by simp)

def phi (n s : ℕ) (D : Finset ℕ) (w : ℕ) : ℕ :=
  if w < n then w else if w - n ∈ D then n + rank D (w - n) else n + s

def rho (n s : ℕ) (D : Finset ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (phi n s D)⟩

def B (n s : ℕ) (D : Finset ℕ) (C : Circuit) (m : ℕ) : List Gate :=
  ((List.range m).filter (fun i => decide (i ∈ D))).map (fun j => rho n s D (gateAt C j))

lemma B_length (n s : ℕ) (D : Finset ℕ) (C : Circuit) (m : ℕ) :
    (B n s D C m).length = rank D m := by
  simp [B, rank]

lemma B_succ (n s : ℕ) (D : Finset ℕ) (C : Circuit) (m : ℕ) :
    B n s D C (m + 1) = B n s D C m ++ (if m ∈ D then [rho n s D (gateAt C m)] else []) := by
  unfold B
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : m ∈ D <;> simp [h]

lemma liftA (n : ℕ) (C : Circuit) (D : Finset ℕ) (x : Fin n → Bool) (m : ℕ)
    (hm : m ≤ C.gates.length)
    (IH : ∀ j ∈ D, val (B n C.gates.length D C m) x (n + rank D j) = true →
      W n C x (n + j) = true ∧ j < m) :
    ∀ w, val (B n C.gates.length D C m) x (phi n C.gates.length D w) = true →
      W n C x w = true ∧ w < n + m := by
  intro w h
  by_cases hw : w < n
  · have hp : phi n C.gates.length D w = w := by simp [phi, hw]
    rw [hp, val_lt _ _ w hw] at h
    exact ⟨by rw [W_input n C x w hw]; exact h, by omega⟩
  · by_cases hd : w - n ∈ D
    · have hp : phi n C.gates.length D w = n + rank D (w - n) := by simp [phi, hw, hd]
      rw [hp] at h
      obtain ⟨h1, h2⟩ := IH (w - n) hd h
      have e : n + (w - n) = w := by omega
      rw [e] at h1
      exact ⟨h1, by omega⟩
    · have hp : phi n C.gates.length D w = n + C.gates.length := by simp [phi, hw, hd]
      rw [hp, val_ge _ _ _ (by rw [B_length]; have := rank_le D m; omega)] at h
      exact absurd h (by simp)

lemma invA (n : ℕ) (C : Circuit) (D : Finset ℕ) (x : Fin n → Bool)
    (hG : ∀ j ∈ D, (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) :
    ∀ m, m ≤ C.gates.length → ∀ j ∈ D,
      val (B n C.gates.length D C m) x (n + rank D j) = true →
      W n C x (n + j) = true ∧ j < m := by
  intro m
  induction m with
  | zero =>
    intro _ j _ h
    rw [val_ge _ _ _ (by rw [B_length]; simp [rank])] at h
    exact absurd h (by simp)
  | succ m ih =>
    intro hm j hjD h
    have ih' := ih (by omega)
    rw [B_succ] at h
    by_cases hmD : m ∈ D
    · rw [if_pos hmD, val_snoc, B_length] at h
      by_cases hj : j = m
      · subst hj
        rw [if_pos rfl] at h
        refine ⟨?_, by omega⟩
        rw [W_gate n C x j (by omega)]
        refine eval_mono _ (hG j hmD) (gateAt C j).inputs
          (fun w => val (B n C.gates.length D C j) x (phi n C.gates.length D w))
          (fun i => if i < n + j then W n C x i else false) ?_ ?_
        · intro w _ hw
          obtain ⟨h1, h2⟩ := liftA n C D x j (by omega) ih' w hw
          rw [if_pos h2]
          exact h1
        · simp only [rho, List.map_map] at h
          exact h
      · have hne : rank D j ≠ rank D m := by
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact (rank_lt D hjD h').ne
          · exact (rank_lt D hmD h').ne'
        rw [if_neg (by omega)] at h
        obtain ⟨h1, h2⟩ := ih' j hjD h
        exact ⟨h1, by omega⟩
    · rw [if_neg hmD, List.append_nil] at h
      obtain ⟨h1, h2⟩ := ih' j hjD h
      exact ⟨h1, by omega⟩

lemma liftB (n : ℕ) (C : Circuit) (D : Finset ℕ) (x : Fin n → Bool) (m : ℕ)
    (hm : m ≤ C.gates.length)
    (hLD : ∀ j, j < C.gates.length → IsLive n C x (n + j) → j ∈ D)
    (IH : ∀ j, j < m → IsLive n C x (n + j) →
      val (B n C.gates.length D C m) x (n + rank D j) = true) :
    ∀ w, w < n + m → IsLive n C x w →
      val (B n C.gates.length D C m) x (phi n C.gates.length D w) = true := by
  intro w hwm hl
  by_cases hw : w < n
  · have hp : phi n C.gates.length D w = w := by simp [phi, hw]
    rw [hp, val_lt _ _ w hw, ← W_input n C x w hw]
    exact live_true n C x w hl
  · have e : n + (w - n) = w := by omega
    have hl' : IsLive n C x (n + (w - n)) := by rw [e]; exact hl
    have hd : w - n ∈ D := hLD (w - n) (by omega) hl'
    have hp : phi n C.gates.length D w = n + rank D (w - n) := by simp [phi, hw, hd]
    rw [hp]
    exact IH (w - n) (by omega) hl'

lemma invB (n : ℕ) (C : Circuit) (D : Finset ℕ) (x : Fin n → Bool)
    (hG : ∀ j ∈ D, (gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or)
    (hLD : ∀ j, j < C.gates.length → IsLive n C x (n + j) → j ∈ D) :
    ∀ m, m ≤ C.gates.length → ∀ j, j < m → IsLive n C x (n + j) →
      val (B n C.gates.length D C m) x (n + rank D j) = true := by
  intro m
  induction m with
  | zero =>
    intro _ j hj _
    omega
  | succ m ih =>
    intro hm j hj hl
    have ih' := ih (by omega)
    rw [B_succ]
    by_cases hmD : m ∈ D
    · rw [if_pos hmD, val_snoc, B_length]
      by_cases hjm : j = m
      · subst hjm
        rw [if_pos rfl]
        have hW := live_true n C x (n + j) hl
        rw [W_gate n C x j (by omega)] at hW
        have key := eval_mono _ (hG j hmD) (gateAt C j).inputs
          (fun i => if i < n + j then W n C x i else false)
          (fun w => val (B n C.gates.length D C j) x (phi n C.gates.length D w)) ?_ hW
        · simp only [rho, List.map_map]
          exact key
        · intro w hwin hw
          by_cases hlt : w < n + j
          · rw [if_pos hlt] at hw
            exact liftB n C D x j (by omega) hLD ih' w hlt
              (live_back n C x j (by omega) hl w hwin hlt hw)
          · rw [if_neg hlt] at hw
            exact absurd hw (by simp)
      · have hjD : j ∈ D := hLD j (by omega) hl
        have hne : rank D j ≠ rank D m := (rank_lt D hjD (by omega)).ne
        rw [if_neg (by omega)]
        exact ih' j (by omega) hl
    · rw [if_neg hmD, List.append_nil]
      have hjm : j ≠ m := by
        intro e
        subst e
        exact hmD (hLD j (by omega) hl)
      exact ih' j (by omega) hl

def C7 (C : Circuit) (k : ℕ) : Circuit :=
  ⟨PEqualNP.NotPremium.replaceByConst C.gates k Bool.false, C.output⟩

lemma C7_len (C : Circuit) (k : ℕ) : (C7 C k).gates.length = C.gates.length := by
  simp [C7, PEqualNP.NotPremium.replaceByConst]

lemma C7_gate_k (C : Circuit) (k : ℕ) (hk : k < C.gates.length) :
    gateAt (C7 C k) k = ⟨GateOp.or, []⟩ := by
  simp [gateAt, C7, PEqualNP.NotPremium.replaceByConst, PEqualNP.NotPremium.constGate,
    List.getD_eq_getElem?_getD, hk]

lemma C7_gate_ne (C : Circuit) (k j : ℕ) (hj : j ≠ k) :
    gateAt (C7 C k) j = gateAt C j := by
  simp [gateAt, C7, PEqualNP.NotPremium.replaceByConst, List.getD_eq_getElem?_getD,
    List.getElem?_set_ne (Ne.symm hj)]

lemma gate_ok (C : Circuit) (hM : Monotone2 C) (j : ℕ) (hj : j < C.gates.length) :
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
      (gateAt C j).inputs.length ≤ 2 := by
  rw [gateAt_eq C j hj]
  obtain ⟨h1, h2⟩ := hM _ (List.getElem_mem hj)
  exact ⟨by simpa using h1, h2⟩

lemma W_big (n : ℕ) (C : Circuit) (x : Fin n → Bool) (w : ℕ) (hw : n + C.gates.length ≤ w) :
    W n C x w = false := by
  unfold W
  exact getD_ge_length _ _ (by rw [wires_length]; exact hw)

lemma W7_k (n : ℕ) (C : Circuit) (k : ℕ) (hk : k < C.gates.length) (x : Fin n → Bool) :
    W n (C7 C k) x (n + k) = false := by
  rw [W_gate n (C7 C k) x k (by rw [C7_len]; exact hk), C7_gate_k C k hk]
  simp [GateOp.eval]

lemma w7_le (n : ℕ) (C : Circuit) (hM : Monotone2 C) (k : ℕ) (hk : k < C.gates.length)
    (x : Fin n → Bool) : ∀ w, W n (C7 C k) x w = true → W n C x w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro h
    by_cases h1 : w < n
    · rw [W_input n _ x w h1] at h
      rw [W_input n C x w h1]
      exact h
    · by_cases h2 : n + C.gates.length ≤ w
      · rw [W_big n (C7 C k) x w (by rw [C7_len]; exact h2)] at h
        exact absurd h (by simp)
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < C.gates.length := by omega
        by_cases hjk : j = k
        · subst hjk
          rw [W7_k n C j hj x] at h
          exact absurd h (by simp)
        · rw [W_gate n (C7 C k) x j (by rw [C7_len]; exact hj), C7_gate_ne C k j hjk] at h
          rw [W_gate n C x j hj]
          refine eval_mono _ (gate_ok C hM j hj).1 _ _ _ ?_ h
          intro a _ ha
          by_cases hlt : a < n + j
          · rw [if_pos hlt] at ha ⊢
            exact ih a hlt ha
          · rw [if_neg hlt] at ha
            exact absurd ha (by simp)

theorem main (n : ℕ) (C : Circuit) (k : ℕ) (X : Finset (Fin n → Bool))
    (hM : Monotone2 C) (hk : k < C.size) (D : Finset ℕ)
    (hD : ∀ j, j ∈ D ↔ (j ∈ (Finset.range C.size).erase k ∧
      ∃ x ∈ X, IsLive n (C7 C k) x (n + j))) :
    ∃ C8 : Circuit, Monotone2 C8 ∧ circuitFun n C8 ≤ circuitFun n C ∧
      (∀ x ∈ X, circuitFun n C8 x = circuitFun n (C7 C k) x) ∧ C8.size ≤ D.card := by
  have hk' : k < C.gates.length := hk
  have hlen := C7_len C k
  have hDlt : ∀ j ∈ D, j < C.gates.length ∧ j ≠ k := by
    intro j hj
    have := ((hD j).mp hj).1
    simp only [Finset.mem_erase, Finset.mem_range, Circuit.size] at this
    exact ⟨this.2, this.1⟩
  have hG : ∀ j ∈ D, (gateAt (C7 C k) j).op = GateOp.and ∨ (gateAt (C7 C k) j).op = GateOp.or := by
    intro j hj
    rw [C7_gate_ne C k j (hDlt j hj).2]
    exact (gate_ok C hM j (hDlt j hj).1).1
  have hLD : ∀ x ∈ X, ∀ j, j < (C7 C k).gates.length → IsLive n (C7 C k) x (n + j) → j ∈ D := by
    intro x hx j hj hl
    rw [hlen] at hj
    refine (hD j).mpr ⟨?_, x, hx, hl⟩
    simp only [Finset.mem_erase, Finset.mem_range, Circuit.size]
    refine ⟨?_, hj⟩
    intro e
    rw [e] at hl
    have := live_true n (C7 C k) x (n + k) hl
    rw [W7_k n C k hk' x] at this
    exact absurd this (by simp)
  have hA : ∀ x : Fin n → Bool, ∀ w,
      val (B n (C7 C k).gates.length D (C7 C k) (C7 C k).gates.length) x
        (phi n (C7 C k).gates.length D w) = true → W n (C7 C k) x w = true := by
    intro x w h
    exact (liftA n (C7 C k) D x _ le_rfl (invA n (C7 C k) D x hG _ le_rfl) w h).1
  refine ⟨⟨B n (C7 C k).gates.length D (C7 C k) (C7 C k).gates.length,
    phi n (C7 C k).gates.length D C.output⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [B, List.mem_map, List.mem_filter, List.mem_range] at hg
    obtain ⟨j, ⟨hj, _⟩, rfl⟩ := hg
    rw [hlen] at hj
    have hok : ((gateAt (C7 C k) j).op = GateOp.and ∨ (gateAt (C7 C k) j).op = GateOp.or) ∧
        (gateAt (C7 C k) j).inputs.length ≤ 2 := by
      by_cases hjk : j = k
      · subst hjk
        rw [C7_gate_k C j hj]
        simp
      · rw [C7_gate_ne C k j hjk]
        exact gate_ok C hM j hj
    refine ⟨?_, ?_⟩
    · have := hok.1
      simpa [rho] using this
    · simpa [rho] using hok.2
  · intro x
    refine Bool.le_iff_imp.mpr ?_
    intro h
    exact w7_le n C hM k hk' x C.output (hA x C.output h)
  · intro x hx
    have h1 : circuitFun n (C7 C k) x = true →
        val (B n (C7 C k).gates.length D (C7 C k) (C7 C k).gates.length) x
          (phi n (C7 C k).gates.length D C.output) = true := by
      intro h
      have hW : W n (C7 C k) x (C7 C k).output = true := h
      have hl := live_out n (C7 C k) x hW
      have hlt : C.output < n + (C7 C k).gates.length := by
        by_contra hge
        have hf := W_big n (C7 C k) x C.output (by omega)
        have hW' : W n (C7 C k) x C.output = true := hW
        rw [hf] at hW'
        exact absurd hW' (by simp)
      exact liftB n (C7 C k) D x _ le_rfl (hLD x hx)
        (invB n (C7 C k) D x hG (hLD x hx) _ le_rfl) C.output hlt hl
    have h2 := hA x C.output
    show val (B n (C7 C k).gates.length D (C7 C k) (C7 C k).gates.length) x
        (phi n (C7 C k).gates.length D C.output) = W n (C7 C k) x C.output
    have h1' : W n (C7 C k) x C.output = true →
        val (B n (C7 C k).gates.length D (C7 C k) (C7 C k).gates.length) x
          (phi n (C7 C k).gates.length D C.output) = true := h1
    cases hv : val (B n (C7 C k).gates.length D (C7 C k) (C7 C k).gates.length) x
        (phi n (C7 C k).gates.length D C.output) <;>
      cases hw : W n (C7 C k) x C.output
    · rfl
    · rw [h1' hw] at hv
      exact absurd hv (by simp)
    · rw [h2 hv] at hw
      exact absurd hw (by simp)
    · rfl
  · show (B n (C7 C k).gates.length D (C7 C k) (C7 C k).gates.length).length ≤ D.card
    rw [B_length, hlen]
    unfold rank
    have hnd : ((List.range C.gates.length).filter (fun i => decide (i ∈ D))).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro j hj
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hj
    exact hj.2


-- gate erasure with a redirect, for a gate that copies an earlier wire
section Erase

open PEqualNP.CircuitMoves

lemma erase_len (n : ℕ) (C : Circuit) (r y : ℕ) (hr : r < C.gates.length) :
    (eraseGate n C r y).gates.length = C.gates.length - 1 := by
  simp only [eraseGate, if_pos hr, List.length_append, List.length_take, List.length_map,
    List.length_drop]
  omega

lemma erase_gate_lo (n : ℕ) (C : Circuit) (r y k : ℕ) (hr : r < C.gates.length) (hk : k < r) :
    gateAt (eraseGate n C r y) k = gateAt C k := by
  have hl := erase_len n C r y hr
  rw [gateAt_eq _ k (by omega), gateAt_eq C k (by omega)]
  simp only [eraseGate, if_pos hr]
  rw [List.getElem_append_left (by simp; omega), List.getElem_take]

lemma erase_gate_hi (n : ℕ) (C : Circuit) (r y k : ℕ) (hr : r < C.gates.length) (hk1 : r ≤ k)
    (hk2 : k + 1 < C.gates.length) :
    gateAt (eraseGate n C r y) k =
      ⟨(gateAt C (k + 1)).op, (gateAt C (k + 1)).inputs.map (eraseRedirect n r y)⟩ := by
  have hl := erase_len n C r y hr
  rw [gateAt_eq _ k (by omega), gateAt_eq C (k + 1) hk2]
  simp only [eraseGate, if_pos hr]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.getElem_map, List.getElem_drop, List.length_take]
  have : r + 1 + (k - min r C.gates.length) = k + 1 := by omega
  simp [this]

lemma erase_mono (n : ℕ) (C : Circuit) (r y : ℕ) (hM : Monotone2 C) :
    Monotone2 (eraseGate n C r y) := by
  unfold eraseGate
  split_ifs with hr
  · intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact hM g (List.mem_of_mem_take h)
    · obtain ⟨g0, h0, rfl⟩ := List.mem_map.1 h
      obtain ⟨a, b⟩ := hM g0 (List.mem_of_mem_drop h0)
      exact ⟨a, by simpa using b⟩
  · exact hM

lemma erase_W (n : ℕ) (C : Circuit) (r y : ℕ) (hr : r < C.gates.length) (hy : y < n + r)
    (x : Fin n → Bool) (hcopy : W n C x (n + r) = W n C x y) :
    ∀ w, W n (eraseGate n C r y) x (eraseRedirect n r y w) = W n C x w := by
  have hl := erase_len n C r y hr
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases h1 : w < n
    · have : eraseRedirect n r y w = w := by unfold eraseRedirect; split_ifs <;> omega
      rw [this, W_input n _ x w h1, W_input n C x w h1]
    by_cases h2 : w < n + r
    · have hrw : eraseRedirect n r y w = w := by unfold eraseRedirect; split_ifs <;> omega
      rw [hrw]
      obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
      rw [W_gate n _ x k (by omega), W_gate n C x k (by omega), erase_gate_lo n C r y k hr (by omega)]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      by_cases hi : i < n + k
      · rw [if_pos hi, if_pos hi]
        have := ih i hi
        have hri : eraseRedirect n r y i = i := by unfold eraseRedirect; split_ifs <;> omega
        rw [hri] at this
        exact this
      · rw [if_neg hi, if_neg hi]
    by_cases h3 : w = n + r
    · subst h3
      have hrw : eraseRedirect n r y (n + r) = y := by unfold eraseRedirect; simp
      rw [hrw, hcopy]
      have := ih y hy
      have hry : eraseRedirect n r y y = y := by unfold eraseRedirect; split_ifs <;> omega
      rw [hry] at this
      exact this
    by_cases h4 : w < n + C.gates.length
    · obtain ⟨k, rfl⟩ : ∃ k, w = n + (k + 1) := ⟨w - n - 1, by omega⟩
      have hrw : eraseRedirect n r y (n + (k + 1)) = n + k := by
        unfold eraseRedirect; split_ifs <;> omega
      rw [hrw, W_gate n _ x k (by omega), W_gate n C x (k + 1) (by omega),
        erase_gate_hi n C r y k hr (by omega) (by omega)]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp]
      by_cases hi : i < n + (k + 1)
      · rw [if_pos hi]
        have hlt : eraseRedirect n r y i < n + k := by
          unfold eraseRedirect; split_ifs <;> omega
        rw [if_pos hlt]
        exact ih i hi
      · rw [if_neg hi]
        have hge : ¬ eraseRedirect n r y i < n + k := by
          unfold eraseRedirect; split_ifs <;> omega
        rw [if_neg hge]
    · have hrw : eraseRedirect n r y w = w - 1 := by unfold eraseRedirect; split_ifs <;> omega
      rw [hrw, W_big n _ x _ (by omega), W_big n C x w (by omega)]

lemma erase_fun (n : ℕ) (C : Circuit) (r y : ℕ) (hr : r < C.gates.length) (hy : y < n + r)
    (hcopy : ∀ x : Fin n → Bool, W n C x (n + r) = W n C x y) :
    circuitFun n (eraseGate n C r y) = circuitFun n C := by
  funext x
  have h := erase_W n C r y hr hy x (hcopy x) C.output
  have ho : (eraseGate n C r y).output = eraseRedirect n r y C.output := by
    simp [eraseGate, hr]
  show W n _ x (eraseGate n C r y).output = W n C x C.output
  rw [ho, h]

end Erase

-- a pinned gate that changes the function has a reader or is the output
lemma unread_same (n : ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length)
    (hno : ∀ k < C.gates.length, j < k → n + j ∉ (gateAt C k).inputs) (x : Fin n → Bool) :
    ∀ w, w ≠ n + j → W n (C7 C j) x w = W n C x w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h1 : w < n
    · rw [W_input n _ x w h1, W_input n C x w h1]
    by_cases h2 : w < n + C.gates.length
    · obtain ⟨k, rfl⟩ : ∃ k, w = n + k := ⟨w - n, by omega⟩
      have hkj : k ≠ j := by omega
      rw [W_gate n _ x k (by rw [C7_len]; omega), W_gate n C x k (by omega), C7_gate_ne C j k hkj]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      by_cases hik : i < n + k
      · rw [if_pos hik, if_pos hik]
        refine ih i hik ?_
        intro e
        subst e
        exact hno k (by omega) (by omega) hi
      · rw [if_neg hik, if_neg hik]
    · rw [W_big n _ x w (by rw [C7_len]; omega), W_big n C x w (by omega)]

-- the shape of a reader of a pinned gate
lemma reader_shape (n : ℕ) (C : Circuit) (hM : Monotone2 C) (j r : ℕ) (hr : r < C.gates.length)
    (hjr : j < r) (hin : n + j ∈ (gateAt C r).inputs) :
    (∀ x : Fin n → Bool, W n (C7 C j) x (n + r) = false) ∨
      ∃ y < n + r, ∀ x : Fin n → Bool, W n (C7 C j) x (n + r) = W n (C7 C j) x y := by
  have hj : j < C.gates.length := by omega
  have hok := gate_ok C hM r hr
  have hg : gateAt (C7 C j) r = gateAt C r := C7_gate_ne C j r (by omega)
  have hW : ∀ x : Fin n → Bool, W n (C7 C j) x (n + r) = (gateAt C r).op.eval
      ((gateAt C r).inputs.map fun i => if i < n + r then W n (C7 C j) x i else false) := by
    intro x
    rw [W_gate n _ x r (by rw [C7_len]; exact hr), hg]
  have hz : ∀ x : Fin n → Bool, W n (C7 C j) x (n + j) = false := fun x => W7_k n C j hj x
  generalize (gateAt C r) = g at hok hin hW
  obtain ⟨op, ins⟩ := g
  simp only at hok hin hW
  rcases hok with ⟨hop, hlen⟩
  match ins, hlen, hin with
  | [a], _, hin =>
    left
    intro x
    simp only [List.mem_singleton] at hin
    subst hin
    rw [hW x]
    rcases hop with rfl | rfl <;> simp [GateOp.eval, hz x]
  | [a, b], _, hin =>
    rcases hop with rfl | rfl
    · left
      intro x
      rw [hW x]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl <;> simp [GateOp.eval, hz x]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl
      · by_cases hb : b < n + r
        · right
          refine ⟨b, hb, fun x => ?_⟩
          rw [hW x]
          simp [GateOp.eval, hz x, hb]
        · left
          intro x
          rw [hW x]
          simp [GateOp.eval, hz x, hb]
      · by_cases ha : a < n + r
        · right
          refine ⟨a, ha, fun x => ?_⟩
          rw [hW x]
          simp [GateOp.eval, hz x, ha]
        · left
          intro x
          rw [hW x]
          simp [GateOp.eval, hz x, ha]
  | [], _, hin => simp at hin
  | _ :: _ :: _ :: _, hl, _ => simp at hl

lemma C7_self (C : Circuit) (j : ℕ) (hj : j < C.gates.length) (hc : gateAt C j = ⟨GateOp.or, []⟩) :
    C7 C j = C := by
  have h2 : C.gates[j] = PEqualNP.NotPremium.constGate false := by
    rw [← gateAt_eq C j hj, hc]; rfl
  unfold C7 PEqualNP.NotPremium.replaceByConst
  rw [← h2, List.set_getElem_self]

-- one peeling step
theorem one_step (n m : ℕ) (E : Finset (Fin m × Fin m)) (row : Fin m × Fin m → Fin n → Bool)
    (C : Circuit) (hM : Monotone2 C) (j : ℕ) (hj : j < C.size)
    (two : 2 ≤ (E.filter fun e => circuitFun n C (row e) = true).card)
    (loss : ((E.filter fun e => circuitFun n C (row e) = true) \
      (E.filter fun e => circuitFun n (C7 C j) (row e) = true)).card ≤ 1) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun n D ≤ circuitFun n C ∧ D.size < C.size ∧
      2 * (E.filter fun e => circuitFun n C (row e) = true).card + D.size ≤
        2 * (E.filter fun e => circuitFun n D (row e) = true).card + C.size := by
  classical
  have hj' : j < C.gates.length := hj
  set hC := E.filter fun e => circuitFun n C (row e) = true with hCdef
  set h7 := E.filter fun e => circuitFun n (C7 C j) (row e) = true with h7def
  have sub7 : h7 ⊆ hC := by
    intro e he
    simp only [h7def, hCdef, Finset.mem_filter] at he ⊢
    exact ⟨he.1, w7_le n C hM j hj' (row e) C.output he.2⟩
  have cardC : hC.card ≤ h7.card + (hC \ h7).card := by
    have := Finset.card_sdiff_add_card_eq_card sub7
    omega
  let X := E.image row
  -- the counted set of 4279
  have hmain := fun (C0 : Circuit) (hM0 : Monotone2 C0) (k : ℕ) (hk : k < C0.size) =>
    main n C0 k X hM0 hk ((Finset.range C0.size).erase k |>.filter
      fun i => ∃ x ∈ X, IsLive n (C7 C0 k) x (n + i)) (fun i => by simp [Finset.mem_filter])
  have agree : ∀ D : Circuit, (∀ x ∈ X, circuitFun n D x = circuitFun n (C7 C j) x) →
      (E.filter fun e => circuitFun n D (row e) = true) = h7 := by
    intro D hD
    ext e
    simp only [h7def, Finset.mem_filter]
    constructor
    · rintro ⟨he, h⟩; exact ⟨he, by rw [← hD (row e) (Finset.mem_image_of_mem row he)]; exact h⟩
    · rintro ⟨he, h⟩; exact ⟨he, by rw [hD (row e) (Finset.mem_image_of_mem row he)]; exact h⟩
  have M7 : Monotone2 (C7 C j) := by
    intro g hg
    simp only [C7, PEqualNP.NotPremium.replaceByConst] at hg
    rcases List.mem_or_eq_of_mem_set hg with h | h
    · exact hM g h
    · subst h; simp [PEqualNP.NotPremium.constGate]
  have hsz : C.size = C.gates.length := rfl
  by_cases L0 : (hC \ h7).card = 0
  · obtain ⟨D, dM, dle, dag, dsz⟩ := hmain C hM j hj
    refine ⟨D, dM, dle, ?_, ?_⟩
    · refine lt_of_le_of_lt dsz (lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) ?_)
      rw [Finset.card_erase_of_mem (by simpa using hj), Finset.card_range]
      omega
    · rw [agree D dag]
      have : D.size ≤ C.size - 1 := by
        refine dsz.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans ?_)
        rw [Finset.card_erase_of_mem (by simpa using hj), Finset.card_range]
      omega
  have L1 : (hC \ h7).card = 1 := by omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 L1
  have heC : e ∈ hC \ h7 := by rw [he]; exact Finset.mem_singleton_self e
  simp only [Finset.mem_sdiff, hCdef, h7def, Finset.mem_filter, not_and] at heC
  obtain ⟨⟨heE, heT⟩, heF⟩ := heC
  have heF' := heF heE
  -- a reader exists
  have hout : C.output ≠ n + j := by
    intro ho
    have : h7 = ∅ := by
      ext e'
      simp only [h7def, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h
      have hw : W n (C7 C j) (row e') (C7 C j).output = true := h
      have : (C7 C j).output = n + j := ho
      rw [this, W7_k n C j hj'] at hw
      exact absurd hw (by simp)
    have h0 : (hC \ h7).card = hC.card := by rw [this, Finset.sdiff_empty]
    omega
  have hread : ∃ r < C.gates.length, j < r ∧ n + j ∈ (gateAt C r).inputs := by
    by_contra hno
    push Not at hno
    have := unread_same n C j hj' hno (row e) C.output hout
    have h1 : W n (C7 C j) (row e) (C7 C j).output = W n C (row e) C.output := this
    have h2 : circuitFun n (C7 C j) (row e) = circuitFun n C (row e) := h1
    rw [h2] at heF'
    exact heF' heT
  obtain ⟨r, hr, hjr, hin⟩ := hread
  rcases reader_shape n C hM j r hr hjr hin with dead | ⟨y, hy, hcopy⟩
  · obtain ⟨D, dM, dle, dag, dsz⟩ := hmain C hM j hj
    have hsub : ((Finset.range C.size).erase j |>.filter
        fun i => ∃ x ∈ X, IsLive n (C7 C j) x (n + i)) ⊆ ((Finset.range C.size).erase j).erase r := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hi ⊢
      refine ⟨?_, hi.1⟩
      rintro rfl
      obtain ⟨x, _, hl⟩ := hi.2
      have := live_true n (C7 C j) x (n + i) hl
      rw [dead x] at this
      exact absurd this (by simp)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp; exact ⟨by omega, hr⟩),
      Finset.card_erase_of_mem (by simpa using hj), Finset.card_range] at hcard
    refine ⟨D, dM, dle, by omega, ?_⟩
    rw [agree D dag]
    omega
  · let C9 := PEqualNP.CircuitMoves.eraseGate n (C7 C j) r y
    have hr7 : r < (C7 C j).gates.length := by rw [C7_len]; exact hr
    have M9 : Monotone2 C9 := erase_mono n _ r y M7
    have f9 : circuitFun n C9 = circuitFun n (C7 C j) := erase_fun n _ r y hr7 hy hcopy
    have l9 : C9.gates.length = C.gates.length - 1 := by
      rw [erase_len n _ r y hr7, C7_len]
    have hj9 : j < C9.gates.length := by omega
    have g9 : gateAt C9 j = ⟨GateOp.or, []⟩ := by
      rw [erase_gate_lo n _ r y j hr7 hjr, C7_gate_k C j hj']
    have s9 : C7 C9 j = C9 := C7_self C9 j hj9 g9
    obtain ⟨D, dM, dle, dag, dsz⟩ := hmain C9 M9 j (show j < C9.size from hj9)
    rw [s9] at dag
    have hcard : ((Finset.range C9.size).erase j |>.filter
        fun i => ∃ x ∈ X, IsLive n (C7 C9 j) x (n + i)).card ≤ C.size - 2 := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (show j < C9.size from hj9)), Finset.card_range]
      show C9.gates.length - 1 ≤ C.gates.length - 2
      omega
    have dag' : ∀ x ∈ X, circuitFun n D x = circuitFun n (C7 C j) x := by
      intro x hx; rw [dag x hx, f9]
    refine ⟨D, dM, ?_, by omega, ?_⟩
    · intro x
      refine le_trans (dle x) ?_
      rw [f9]
      refine Bool.le_iff_imp.mpr fun h => ?_
      exact w7_le n C hM j hj' x C.output h
    · rw [agree D dag']
      omega

theorem peel (n m : ℕ) (E : Finset (Fin m × Fin m)) (row : Fin m × Fin m → Fin n → Bool) :
    ∀ s, ∀ C : Circuit, C.size = s → Monotone2 C → ∃ D : Circuit, Monotone2 D ∧
      circuitFun n D ≤ circuitFun n C ∧ D.size ≤ C.size ∧
      2 * (E.filter fun e => circuitFun n C (row e) = true).card + D.size ≤
        2 * (E.filter fun e => circuitFun n D (row e) = true).card + C.size ∧
      ((E.filter fun e => circuitFun n D (row e) = true).card ≤ 1 ∨
        ∀ j < D.size, 2 ≤ ((E.filter fun e => circuitFun n D (row e) = true) \
          (E.filter fun e => circuitFun n
            ⟨PEqualNP.NotPremium.replaceByConst D.gates j false, D.output⟩ (row e) = true)).card) := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro C hs hM
    by_cases stop : (E.filter fun e => circuitFun n C (row e) = true).card ≤ 1 ∨
        ∀ j < C.size, 2 ≤ ((E.filter fun e => circuitFun n C (row e) = true) \
          (E.filter fun e => circuitFun n
            ⟨PEqualNP.NotPremium.replaceByConst C.gates j false, C.output⟩ (row e) = true)).card
    · exact ⟨C, hM, le_rfl, le_rfl, le_rfl, stop⟩
    push Not at stop
    obtain ⟨two, j, hj, small⟩ := stop
    obtain ⟨D1, m1, le1, sz1, sc1⟩ := one_step n m E row C hM j hj (by omega) (by
      have : C7 C j = ⟨PEqualNP.NotPremium.replaceByConst C.gates j false, C.output⟩ := rfl
      rw [this]; omega)
    obtain ⟨D, mD, leD, szD, scD, fin⟩ := ih D1.size (by omega) D1 rfl m1
    exact ⟨D, mD, le_trans leD le1, by omega, by omega, fin⟩

end PEqualNP.Outside.L_meta_6520_aux

theorem PEqualNP.Outside.L_meta_6520 : ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x2 × Fin x2)) (x4 : Fin x2 × Fin x2 → Fin x1 → Bool),   have x5 : PEqualNP.CircuitLowerBounds.Circuit → Finset (Fin x2 × Fin x2) := fun (x5 : PEqualNP.CircuitLowerBounds.Circuit) => {x6 ∈ x3 | PEqualNP.MetaComplexity.circuitFun x1 x5 (x4 x6) = Bool.true};   ∀ (x6 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x6 → ∃ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x8 ∧ PEqualNP.MetaComplexity.circuitFun x1 x8 ≤ PEqualNP.MetaComplexity.circuitFun x1 x6 ∧ x8.size ≤ x6.size ∧ (2 : ℕ) * (x5 x6).card + x8.size ≤ (2 : ℕ) * (x5 x8).card + x6.size ∧ ((x5 x8).card ≤ (1 : ℕ) ∨ ∀ x9 < x8.size, (2 : ℕ) ≤ (x5 x8 \ x5 { gates := PEqualNP.NotPremium.replaceByConst x8.gates x9 Bool.false, output := x8.output : PEqualNP.CircuitLowerBounds.Circuit }).card) := by
  intro x1 x2 x3 x4
  dsimp only
  intro x6 hM
  exact PEqualNP.Outside.L_meta_6520_aux.peel x1 x2 x3 x4 x6.size x6 rfl hM
