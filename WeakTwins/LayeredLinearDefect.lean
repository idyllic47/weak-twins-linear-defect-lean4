import Std
import WeakTwins.Core

/-!
# Linear defect for weak twins in layered permutations

Compressing equal layer pairs gives a strictly increasing map between two subsets of layers.
For each support, disjoint path chunks give independent rank tests. Counting
rank words produces one assignment with many failed tests for every support.
Each such chunk contains an unused position. A final bottom layer preserves
that defect while extending the permutation to the prescribed length.
-/

namespace WeakTwins

/-- Increasing blocks with strictly decreasing value intervals. -/
def layered : List Nat → List Nat
  | [] => []
  | a :: t => List.range' t.sum a ++ layered t

/-- Zero-based block index. Positions past the end map to the block count. -/
def layerOf : List Nat → Nat → Nat
  | [], _ => 0
  | a :: t, i => if i < a then 0 else layerOf t (i-a) + 1

@[simp] theorem layered_length (sizes : List Nat) : (layered sizes).length = sizes.sum := by
  induction sizes <;> simp [layered, *]

theorem layered_perm (sizes : List Nat) : IsPerm sizes.sum (layered sizes) := by
  induction sizes with
  | nil => exact List.Perm.refl []
  | cons a t ih =>
    unfold IsPerm at *
    rw [layered, List.sum_cons, Nat.add_comm, List.range_add]
    simpa [← List.range'_eq_map_range] using
      (ih.append_left (List.range' t.sum a)).trans List.perm_append_comm

private theorem frontValue {a i : Nat} {t : List Nat} (hi : i < a) :
    (layered (a::t)).getD i 0 = t.sum+i := by
  simp [layered,List.getD_eq_getElem?_getD,List.getElem?_append,hi]

private theorem tailValue {a i : Nat} {t : List Nat} (hi : a ≤ i) :
    (layered (a::t)).getD i 0 = (layered t).getD (i-a) 0 := by
  simp [layered,List.getD_eq_getElem?_getD,List.getElem?_append,Nat.not_lt.mpr hi]

theorem layer_bounds (t : List Nat) (i : Nat) (h : i < t.sum) :
    layerOf t i < t.length ∧ (layered t).getD i 0 < t.sum := by
  induction t generalizing i with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.sum_cons] at h ⊢
    by_cases hi : i < a
    · rw [frontValue hi]; simp [layerOf, hi]; omega
    · rw [tailValue (Nat.le_of_not_gt hi)]
      have := ih (i-a) (by omega)
      simp only [layerOf,hi,↓reduceIte,List.length_cons]; omega

theorem layered_order (t : List Nat) {i j : Nat} (ij : i < j) (hj : j < t.sum) :
    layerOf t i ≤ layerOf t j ∧
    ((layered t).getD i 0 < (layered t).getD j 0 ↔ layerOf t i = layerOf t j) := by
  induction t generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    simp only [List.sum_cons] at hj
    by_cases h : j < a
    · have g : i < a := by omega
      rw [frontValue g, frontValue h]; simp [layerOf,h,g,ij]
    · rw [tailValue (by omega : a ≤ j)]
      by_cases g : i < a
      · rw [frontValue g]
        have := (layer_bounds t (j-a) (by omega)).2
        simp only [layerOf,g,h,↓reduceIte]; omega
      · rw [tailValue (by omega : a ≤ i)]
        simpa [layerOf,g,h] using ih (i := i-a) (j := j-a) (by omega) (by omega)

theorem layer_interval (t : List Nat) (r : Nat) :
    ∃ start, ∀ i, i < t.sum → layerOf t i = r →
      start ≤ i ∧ i < start + t.getD r 0 := by
  induction t generalizing r with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    cases r with
    | zero =>
      refine ⟨0, ?_⟩
      intro i _ h
      by_cases hi : i < a <;> simp_all [layerOf,List.getD]
    | succ r =>
      obtain ⟨s,hs⟩ := ih r
      refine ⟨a+s, ?_⟩
      intro i hi h
      simp only [List.sum_cons] at hi
      by_cases g : i < a
      · simp [layerOf,g] at h
      · have eq : layerOf t (i-a) = r := by simpa [layerOf,g] using h
        have := hs (i-a) (by omega) eq
        change a+s ≤ i ∧ i < a+s+t.getD r 0
        omega

/-- Repeated columns represent the multiplicity of a single support edge. -/
def LayerEdgeOrder (a b : Nat × Nat) := a = b ∨ a.1 < b.1 ∧ a.2 < b.2

def layerColumns (t xs ys : List Nat) :=
  (xs.zip ys).map (fun z => (layerOf t z.1, layerOf t z.2))

def layerUse (r : Nat) (es : List (Nat × Nat)) :=
  (es.countP (fun z => z.1 == r)) + (es.countP (fun z => z.2 == r))

private theorem edgeTrans {a b c : (Nat × Nat)} (h : LayerEdgeOrder a b) (h' : LayerEdgeOrder b c) : LayerEdgeOrder a c := by
  rcases h with rfl | h
  · exact h'
  rcases h' with rfl | h'
  · exact Or.inr h
  · exact Or.inr ⟨by omega,by omega⟩

private theorem pairedLayers (p : List Nat) (label : Nat → Nat)
    (step : ∀ i j, i < j → j < p.length → label i ≤ label j ∧
      (p.getD i 0 < p.getD j 0 ↔ label i = label j)) (ps : List (Nat × Nat))
    (hx : IsSubseq p (ps.map Prod.fst))
    (hy : IsSubseq p (ps.map Prod.snd))
    (signs : SameUpDown p (ps.map Prod.fst) (ps.map Prod.snd)) :
    (ps.map (fun z : (Nat × Nat) => (label z.1,label z.2))).Pairwise LayerEdgeOrder := by
  induction ps with
  | nil => exact .nil
  | cons e ps ih =>
    cases ps with
    | nil => simp
    | cons f fs =>
      have left := List.pairwise_cons.mp hx.1
      have right := List.pairwise_cons.mp hy.1
      have hx' : IsSubseq p ((f::fs).map Prod.fst) :=
        ⟨left.2,fun i hi => hx.2 i (List.mem_cons_of_mem _ hi)⟩
      have hy' : IsSubseq p ((f::fs).map Prod.snd) :=
        ⟨right.2,fun i hi => hy.2 i (List.mem_cons_of_mem _ hi)⟩
      simp only [SameUpDown,values,List.map_cons,shape,List.cons.injEq,decide_eq_decide] at signs
      have rest := ih hx' hy' signs.2
      have ka := step e.1 f.1 (left.1 _ (by simp)) (by
        exact hx'.2 f.1 (by simp))
      have kb := step e.2 f.2 (right.1 _ (by simp)) (by
        exact hy'.2 f.2 (by simp))
      have same := ka.2.symm.trans (signs.1.trans kb.2)
      have adj : LayerEdgeOrder ((label e.1,label e.2)) ((label f.1,label f.2)) := by
        by_cases eq : label e.1 = label f.1
        · exact Or.inl (Prod.ext eq (same.mp eq))
        · exact Or.inr ⟨by dsimp; omega,by dsimp; omega⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_,rest⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact adj
      · exact edgeTrans adj ((List.pairwise_cons.mp rest).1 y h)


theorem layer_columns_spec {t xs ys : List Nat} {w : Nat} (v : Valid (layered t) w xs ys) :
    let es := layerColumns t xs ys
    es.length = w ∧ es.Pairwise LayerEdgeOrder ∧
    (∀ e ∈ es, e.1 < t.length ∧ e.2 < t.length) ∧
    ∀ r, layerUse r es ≤ t.getD r 0 := by
  let p := layered t
  have step i j (ij : i < j) (hj : j < p.length) :=
    layered_order t ij (by simpa [p] using hj)
  let label := layerOf t
  let ps := xs.zip ys
  have len := v.lx.trans v.ly.symm
  have mx : ps.map Prod.fst = xs := List.map_fst_zip (by omega)
  have my : ps.map Prod.snd = ys := List.map_snd_zip (by omega)
  have ord := pairedLayers p label step ps (mx ▸ v.left) (my ▸ v.right) (by rw [mx,my]; exact v.signs)
  let es := ps.map (fun z => (label z.1,label z.2))
  have xl : ∀ i ∈ xs, i < p.length := by exact v.left.2
  have yl : ∀ i ∈ ys, i < p.length := by exact v.right.2
  have nd : (xs++ys).Nodup := List.nodup_append.mpr
    ⟨v.left.1.imp Nat.ne_of_lt,v.right.1.imp Nat.ne_of_lt,fun i hi j hj eq => v.apart i hi (eq ▸ hj)⟩
  have dom (e : (Nat × Nat)) (he : e ∈ es) : e.1 < t.length ∧ e.2 < t.length := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have x : z.1 ∈ xs := mx ▸ List.mem_map_of_mem hz
    have y : z.2 ∈ ys := my ▸ List.mem_map_of_mem hz
    exact ⟨(layer_bounds t _ (by simpa [p] using xl _ x)).1,
      (layer_bounds t _ (by simpa [p] using yl _ y)).1⟩
  have cap (r : Nat) : layerUse r es ≤ t.getD r 0 := by
    let sel (i : Nat) := label i == r
    let chosen := (xs++ys).filter sel
    obtain ⟨s,range⟩ := layer_interval t r
    have sub : chosen ⊆ List.range' s (t.getD r 0) := by
      intro i hi
      obtain ⟨hm,eq⟩ := List.mem_filter.mp hi
      have hk : i < p.length := (List.mem_append.mp hm).elim (xl i) (yl i)
      exact List.mem_range'_1.mpr (range i (by simpa [p] using hk) (eq_of_beq eq))
    have bound := (nd.sublist List.filter_sublist).length_le_of_subset sub
    rw [List.length_range'] at bound
    have counts : layerUse r es = chosen.length := by
      change _ = ((xs++ys).filter sel).length
      rw [← List.countP_eq_length_filter,List.countP_append,← mx,← my]
      simp only [layerUse,es,List.countP_map]; rfl
    exact counts ▸ bound

  exact ⟨by simp [layerColumns,v.lx,v.ly], ord, dom, cap⟩

/-- In a column list bounded by block M, the first occurrence of M forces
all remaining columns to repeat that edge. -/
theorem split_last_edge {M : Nat} (es : List (Nat × Nat))
    (ord : es.Pairwise LayerEdgeOrder)
    (dom : ∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M) :
    ∃ pre u v k, es = pre ++ List.replicate k (u,v) ∧
    (∀ e ∈ pre, e.1 < M ∧ e.2 < M) ∧
    (0 < k → (u = M ∨ v = M) ∧ u ≤ M ∧ v ≤ M) := by
  induction es with
  | nil => exact ⟨[],0,0,0,by simp,by simp,by simp⟩
  | cons e es ih =>
    obtain ⟨h,rest⟩ := List.pairwise_cons.mp ord
    have tail := fun f (hf : f ∈ es) => dom f (List.mem_cons_of_mem _ hf)
    have de := dom e (by simp)
    by_cases old : e.1 < M ∧ e.2 < M
    · obtain ⟨pre,u,v,k,eq,small,last⟩ := ih rest tail
      exact ⟨e::pre,u,v,k,by simp [eq],by simpa using And.intro old small,last⟩
    · have same (f) (hf : f ∈ es) : f = e := by
        have := tail f hf
        rcases h f hf with eq | lt
        · exact eq.symm
        · omega
      exact ⟨[],e.1,e.2,es.length+1,by
        simpa [List.replicate_succ] using (List.eq_replicate_iff.mpr ⟨rfl,same⟩ :
          es = List.replicate es.length e), by simp, fun _ => ⟨by omega,de⟩⟩

/-- Appending the bottom block adds a constant to every old value. -/
theorem append_layer_value (t : List Nat) (d i : Nat) (hi : i < t.sum) :
    (layered (t ++ [d])).getD i 0 = (layered t).getD i 0 + d := by
  induction t generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.cons_append]
    by_cases g : i < a
    · rw [frontValue g,frontValue g]; simp; omega
    · rw [tailValue (by omega : a ≤ i),tailValue (by omega : a ≤ i)]
      exact ih _ (by simp only [List.sum_cons] at hi; omega)

theorem append_layer_index (t : List Nat) (d i : Nat) (hi : i < t.sum + d) :
    layerOf (t ++ [d]) i < t.length ↔ i < t.sum := by
  induction t generalizing i with
  | nil => simp
  | cons a t ih =>
    by_cases g : i < a
    · simp [layerOf,g]; omega
    · simp only [List.cons_append,layerOf,g,↓reduceIte,List.length_cons,
        Nat.add_lt_add_iff_right,List.sum_cons]
      rw [ih (i-a) (by simp only [List.sum_cons] at hi; omega)]
      omega

private theorem shiftedShape (xs : List Nat) (d : Nat) :
    shape (xs.map (· + d)) = shape xs := by
  match xs with
  | [] | [_] => rfl
  | a::b::rest =>
    simpa only [List.map_cons,shape,Nat.add_lt_add_iff_right,List.cons.injEq,true_and]
      using shiftedShape (b::rest) d

private theorem takeShape (xs : List Nat) (k : Nat) :
    shape (xs.take k) = (shape xs).take (k-1) := by
  induction k generalizing xs with
  | zero => simp [shape]
  | succ k ih =>
    match xs,k with
    | [],_ | [_],_ | _::_::_,0 => simp [shape]
    | a::b::xs,k+1 =>
      simpa only [List.take_succ_cons,shape,Nat.add_one_sub_one,List.cons.injEq,true_and] using
        congrArg (List.cons (decide (a < b))) (ih (b::xs))

private theorem oldPrefix {t xs ys w d k} (v : Valid (layered (t ++ [d])) w xs ys)
    (hk : k ≤ w) (hx : ∀ i ∈ xs.take k, i < t.sum) (hy : ∀ i ∈ ys.take k, i < t.sum) :
    HasWeakTwins (layered t) k := by
  have L := List.take_sublist k xs
  have R := List.take_sublist k ys
  refine ⟨xs.take k,ys.take k,⟨⟨v.left.1.sublist L,by simpa using hx⟩,
    ⟨v.right.1.sublist R,by simpa using hy⟩,
    fun i hi hy => v.apart i (L.subset hi) (R.subset hy),by simp [v.lx,hk],
    by simp [v.ly,hk],?_⟩⟩
  have shift (l : List Nat) (h : ∀ i ∈ l, i < t.sum) :
      values (layered (t ++ [d])) l = (values (layered t) l).map (· + d) := by
    unfold values
    rw [List.map_map]
    exact List.map_congr_left fun i hi => append_layer_value t d i (h i hi)
  have eq := congrArg (List.take (k-1)) v.signs
  change (shape (values _ _)).take _ = (shape (values _ _)).take _ at eq
  rw [← takeShape, ← takeShape] at eq
  unfold values at eq
  rw [← List.map_take, ← List.map_take] at eq
  change shape (values _ _) = shape (values _ _) at eq
  rw [shift _ hx,shift _ hy,shiftedShape,shiftedShape] at eq
  exact eq


theorem bottom_layer_padding {t : List Nat} {A d w : Nat}
    (cap : ∀ a ∈ t, a ≤ A) (wide : 2*A ≤ d)
    (h : HasWeakTwins (layered (t ++ [d])) w) :
    ∃ k, HasWeakTwins (layered t) k ∧ 2*w ≤ 2*k+d := by
  obtain ⟨xs,ys,v⟩ := h
  let full := t ++ [d]
  let es := layerColumns full xs ys
  obtain ⟨len,ord,dom,budget⟩ := layer_columns_spec v
  obtain ⟨pre,a,b,j,eq,small,last⟩ := split_last_edge (M := t.length) es ord
    (by intro e he; have H := dom e he; simp at H; omega)
  have total := congrArg List.length eq
  simp only [List.length_append,List.length_replicate] at total
  change es.length = w at len
  let k := pre.length
  have hk : k ≤ w := by dsimp [k]; omega
  have first : es.take k = pre := by rw [eq]; simp [k]
  let ps := xs.zip ys
  have mx : ps.map Prod.fst = xs := List.map_fst_zip (by simp [v.lx,v.ly])
  have my : ps.map Prod.snd = ys := List.map_snd_zip (by simp [v.ly,v.lx])
  have inside (z : Nat × Nat) (hz : z ∈ ps.take k) :
      z.1 < t.sum ∧ z.2 < t.sum := by
    have hmem : (layerOf full z.1, layerOf full z.2) ∈ pre := by
      rw [← first]; unfold es layerColumns; rw [← List.map_take]
      exact List.mem_map_of_mem hz
    have both := small _ hmem
    have hz' := (List.take_sublist k ps).subset hz
    have x : z.1 ∈ xs := mx ▸ List.mem_map_of_mem hz'
    have y : z.2 ∈ ys := my ▸ List.mem_map_of_mem hz'
    exact ⟨(append_layer_index t d _ (by simpa using v.left.2 _ x)).mp both.1,
      (append_layer_index t d _ (by simpa using v.right.2 _ y)).mp both.2⟩
  refine ⟨k,oldPrefix v hk ?_ ?_,?_⟩
  · rw [← mx,← List.map_take]; intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (inside z hz).1
  · rw [← my,← List.map_take]; intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (inside z hz).2
  · suffices 2*j ≤ d by dsimp [k]; omega
    by_cases hj : j = 0
    · simp [hj]
    obtain ⟨touch,da,db⟩ := last (by omega)
    have charge (r : Nat) :
        (if a = r then j else 0) + (if b = r then j else 0) ≤ full.getD r 0 := by
      have lim := budget r
      change layerUse r es ≤ full.getD r 0 at lim
      rw [eq] at lim
      simp only [layerUse,List.countP_append,List.countP_replicate,beq_iff_eq] at lim
      omega
    have endCap : full.getD t.length 0 = d := by
      simp [full,List.getD_eq_getElem?_getD]
    have oldCap r (hr : r < t.length) : full.getD r 0 ≤ A := by
      simpa [full,List.getD_eq_getElem?_getD,List.getElem?_append,hr] using
        cap t[r] (List.getElem_mem hr)
    by_cases ab : a = b
    · have same : a = t.length ∧ b = t.length := by omega
      have := charge t.length
      simp only [same.1,same.2,↓reduceIte,endCap] at this; omega
    · rcases touch with ha | hb
      · have := charge b
        have := oldCap b (by omega)
        simp only [ab,↓reduceIte] at *; omega
      · have := charge a
        have := oldCap a (by omega)
        simp only [Ne.symm ab,↓reduceIte] at *; omega


/-- The finite counting statement needed before adding the bottom layer. -/
def LayerDefectFamily (A : Nat) : Prop :=
  ∀ m, 0 < m → ∃ t : List Nat, t.length = m ∧ (∀ a ∈ t, a ≤ A) ∧
    ∀ w, HasWeakTwins (layered t) w → m < 32768 * (t.sum - 2*w)

theorem linear_defect_of_family {A : Nat} (pos : 0 < A)
    (family : LayerDefectFamily A) (n : Nat) (hn : 6*A ≤ n) :
    n < 65536*A*(n-2*wt n) := by
  let q := n/A
  let m := q-2
  have hq : 6 ≤ q := (Nat.le_div_iff_mul_le pos).mpr hn
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨t,len,cap,bad⟩ := family m hm
  have sumBound (l : List Nat) (h : ∀ a ∈ l, a ≤ A) : l.sum ≤ l.length*A := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have := ih (fun x hx => h x (by simp [hx]))
      have := h a (by simp)
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  have sz := sumBound t cap
  rw [len] at sz
  have qa : q*A ≤ n := Nat.div_mul_le_self n A
  have eq : q = m+2 := by dsimp [m]; omega
  rw [eq,Nat.add_mul] at qa
  let d := n-t.sum
  have wide : 2*A ≤ d := by dsimp [d]; omega
  have full : (t ++ [d]).sum = n := by simp [d]; omega
  have twins := (wt_spec n (wt n)).mp (Nat.le_refl _) _ (full ▸ layered_perm (t ++ [d]))
  obtain ⟨k,hk,padded⟩ := bottom_layer_padding cap wide twins
  have defect : t.sum-2*k ≤ n-2*wt n := by dsimp [d] at padded; omega
  have few := Nat.lt_of_lt_of_le (bad k hk) (Nat.mul_le_mul_left 32768 defect)
  have upper : n < (q+1)*A := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self q)
  have bound : q+1 ≤ 2*m := by omega
  have le := Nat.mul_le_mul_right A bound
  have scaled := Nat.mul_lt_mul_of_pos_right few pos
  calc
    n < (q+1)*A := upper
    _ ≤ (2*m)*A := le
    _ = 2*(m*A) := Nat.mul_assoc ..
    _ < 2*((32768*(n-2*wt n))*A) := by omega
    _ = _ := by grind


/-- Compressed support and the positive multiplicities encoded by its runs. -/
theorem compress_columns (es : List (Nat × Nat)) (ord : es.Pairwise LayerEdgeOrder) :
    ∃ runs : List ((Nat × Nat) × Nat),
      runs.flatMap (fun e => List.replicate e.2 e.1) = es ∧
      (∀ e ∈ runs, 0 < e.2) ∧
      runs.Pairwise (fun e f => e.1.1 < f.1.1 ∧ e.1.2 < f.1.2) ∧
      (runs.map Prod.snd).sum = es.length := by
  induction es with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨rs,expand,pos,inc,total⟩ := ih tail
    have rel (e) (he : e ∈ rs) : LayerEdgeOrder x e.1 := by
      apply first
      rw [← expand]
      exact List.mem_flatMap.mpr ⟨e,he,by simp [Nat.ne_of_gt (pos e he)]⟩
    cases rs with
    | nil =>
      simp at expand
      subst xs
      exact ⟨[(x,1)],by simp,by simp,by simp,by simp⟩
    | cons e rs =>
      rcases rel e (by simp) with same | lt
      · refine ⟨(x,e.2+1)::rs,?_,?_,?_,?_⟩
        · simp [← expand,same,List.replicate_succ]
        · simpa using fun a (ha : a ∈ rs) => pos a (by simp [ha])
        · simpa [same,List.pairwise_cons] using inc
        · simp at total ⊢; omega
      · refine ⟨(x,1)::e::rs,by simp [← expand],by simpa using pos,?_,?_⟩
        · apply List.pairwise_cons.mpr
          refine ⟨?_,inc⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lt
          · have h := (List.pairwise_cons.mp inc).1 z hz
            exact ⟨Nat.lt_trans lt.1 h.1,Nat.lt_trans lt.2 h.2⟩
        · simp at total ⊢; omega

/-- Increasing subsets of the initial segment, encoded by successive binary choices. -/
def layerSubsets : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let rest := (layerSubsets n).map (List.map Nat.succ)
    rest ++ rest.map (0 :: ·)

theorem layerSubsets_length (n : Nat) : (layerSubsets n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layerSubsets,ih,Nat.pow_succ]; omega

theorem mem_layerSubsets {l : List Nat} {n : Nat} (inc : l.Pairwise (· < ·))
    (dom : ∀ a ∈ l, a < n) : l ∈ layerSubsets n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [layerSubsets]
    | cons a l => have := dom a (by simp); omega
  | succ n ih =>
    have shift (xs : List Nat) (h : xs.Pairwise (· < ·))
        (b : ∀ a ∈ xs, 0 < a ∧ a < n+1) :
        xs ∈ (layerSubsets n).map (List.map Nat.succ) := by
      let ys := xs.map (· - 1)
      have hy : ys.Pairwise (· < ·) := by
        apply List.pairwise_map.mpr
        exact h.imp_of_mem (by intro a c ha hc ac; have := b a ha; omega)
      have sub := ih hy (by intro a ha; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
                            have := b x hx; omega)
      refine List.mem_map.mpr ⟨ys,sub,?_⟩
      simp only [ys,List.map_map]
      exact List.map_congr_left (g := id) (by intro a ha; have := b a ha; dsimp; omega)
        |>.trans (by simp)
    simp only [layerSubsets,List.mem_append]
    cases l with
    | nil => exact Or.inl (shift [] .nil (by simp))
    | cons a l =>
      by_cases h : a = 0
      · subst a; apply Or.inr
        apply List.mem_map_of_mem
        apply shift l (List.pairwise_cons.mp inc).2
        intro b hb
        exact ⟨(List.pairwise_cons.mp inc).1 b hb,dom b (by simp [hb])⟩
      · apply Or.inl (shift _ inc ?_)
        intro b hb
        refine ⟨?_,dom b hb⟩
        rcases List.mem_cons.mp hb with rfl | hh
        · omega
        · have := (List.pairwise_cons.mp inc).1 b hh; omega

def layerSupports (m : Nat) :=
  (layerSubsets m).flatMap fun l => (layerSubsets m).map (l.zip ·)

theorem layerSupports_length (m : Nat) : (layerSupports m).length = 4^m := by
  simp [layerSupports,List.length_flatMap,layerSubsets_length,List.map_const', List.sum_replicate_nat, ← Nat.mul_pow]

theorem mem_layerSupports {es : List (Nat × Nat)} {m : Nat}
    (inc : es.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2))
    (dom : ∀ e ∈ es, e.1 < m ∧ e.2 < m) : es ∈ layerSupports m := by
  have src := mem_layerSubsets (n := m) (List.pairwise_map.mpr (inc.imp fun h => h.1) :
    (es.map Prod.fst).Pairwise (· < ·)) (by simpa using fun e he => (dom e he).1)
  have dst := mem_layerSubsets (n := m) (List.pairwise_map.mpr (inc.imp fun h => h.2) :
    (es.map Prod.snd).Pairwise (· < ·)) (by intro a ha; obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha; exact (dom e he).2)
  exact List.mem_flatMap.mpr ⟨_,src,List.mem_map.mpr ⟨_,dst,by simpa using List.zip_unzip es⟩⟩


/-- Undirected nonloop adjacency. Components are listed from smaller to larger vertex. -/
def Linked (es : List (Nat × Nat)) (i j : Nat) := (i,j) ∈ es ∨ (j,i) ∈ es

/-- Consecutive vertices of a path, in increasing order. -/
def steps : List Nat → List (Nat × Nat)
  | x::y::t => (x,y) :: steps (y::t)
  | _ => []

private theorem steps_snoc (t : List Nat) (a b : Nat) :
    steps (t ++ [a,b]) = steps (t ++ [a]) ++ [(a,b)] := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    cases t with
    | nil => rfl
    | cons y t => exact congrArg ((x,y) :: ·) ih

private theorem followed_or_last {u : Nat} {p : List Nat} (h : u ∈ p) :
    (∃ t, p = t ++ [u]) ∨ ∃ v, (u,v) ∈ steps p := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  cases t with
  | nil => exact Or.inl ⟨_,rfl⟩
  | cons v t =>
    right; refine ⟨v,?_⟩
    clear h
    induction s with
    | nil => simp [steps]
    | cons x s ih =>
      cases s with
      | nil => exact List.mem_cons_of_mem _ ih
      | cons y s => exact List.mem_cons_of_mem _ ih

private theorem incident_top_unique {es : List (Nat × Nat)} {u v : Nat}
    (side : (∀ e ∈ es, e.1 < u) ∨ (∀ e ∈ es, e.2 < u))
    (uv : u < v) (edge : Linked es u v) : False := by
  rcases side with h | h <;> rcases edge with he | he <;> have := h _ he <;> dsimp at this <;> omega

/-- A vertex partition into increasing paths. Its steps are exactly the
nonloop support edges after orienting them from smaller to larger endpoint. -/
structure PathPartition (m : Nat) (es : List (Nat × Nat)) (ps : List (List Nat)) : Prop where
  cover : ps.flatten.Perm (List.range m)
  ordered : ∀ p ∈ ps, p.Pairwise (· < ·)
  edges : ∀ i j, (i,j) ∈ ps.flatMap steps ↔ i < j ∧ Linked es i j

private theorem path_top_extend {ps : List (List Nat)} {m u : Nat}
    (mem : u ∈ ps.flatten) (bound : ∀ a ∈ ps.flatten, a < m)
    (ord : ∀ p ∈ ps, p.Pairwise (· < ·))
    (terminal : ∀ v, (u,v) ∉ ps.flatMap steps) :
    ∃ qs : List (List Nat), qs.flatten.Perm (m :: ps.flatten) ∧
      (∀ p ∈ qs, p.Pairwise (· < ·)) ∧
      ∀ e, e ∈ qs.flatMap steps ↔ e = (u,m) ∨ e ∈ ps.flatMap steps := by
  obtain ⟨p,hp,hu⟩ := List.mem_flatten.mp mem
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hp
  have tail := followed_or_last hu
  rcases tail with ⟨r,rfl⟩ | ⟨v,hv⟩
  · refine ⟨s ++ (r ++ [u,m]) :: t, ?_, ?_, ?_⟩
    · simp only [List.flatten_append,List.flatten_cons]
      apply List.perm_iff_count.mpr
      intro i
      simp [List.count_cons,Nat.add_comm,Nat.add_left_comm]
    · intro q hq
      simp only [List.mem_append,List.mem_cons] at hq
      rcases hq with hs | rfl | ht
      · exact ord q (by simp [hs])
      · rw [show r ++ [u,m] = (r ++ [u]) ++ [m] by simp]
        apply List.pairwise_append.mpr
        refine ⟨ord _ (by simp),by simp,?_⟩
        intro a ha b hb
        obtain rfl := List.mem_singleton.mp hb
        exact bound a (List.mem_flatten.mpr ⟨_,by simp,ha⟩)
      · exact ord q (by simp [ht])
    · intro e
      simp [steps_snoc,or_left_comm]
  · exact False.elim (terminal v (List.mem_flatMap.mpr ⟨p,by simp,hv⟩))


theorem exists_path_partition (m : Nat) (es : List (Nat × Nat))
    (ord : es.Pairwise LayerEdgeOrder) (dom : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    ∃ ps, PathPartition m es ps := by
  induction m generalizing es with
  | zero =>
    have nil : es = [] := by
      cases es with
      | nil => rfl
      | cons e es => have := dom e (by simp); omega
    exact ⟨[],by constructor <;> simp [nil,Linked]⟩
  | succ m ih =>
    obtain ⟨pre,a,b,k,rfl,small,last⟩ := split_last_edge (M := m) es ord
      (by intro e he; have := dom e he; omega)
    obtain ⟨earlier,_,cross⟩ := List.pairwise_append.mp ord
    obtain ⟨ps,P⟩ := ih pre earlier small
    have cover : (m :: ps.flatten).Perm (List.range (m+1)) := (P.cover.cons m).trans (by
      rw [List.range_succ]; exact List.perm_append_comm (l₁ := [m]))
    by_cases active : 0 < k ∧ a ≠ b
    · obtain ⟨top,da,db⟩ := last active.1
      have hk := Nat.ne_of_gt active.1
      have pair (e) (he : e ∈ pre) : e.1 < a ∧ e.2 < b := by
        rcases cross e he (a,b) (by simp [hk]) with eq | lt
        · subst e; have := small _ he; dsimp at this; omega
        · exact lt
      let u := min a b
      have ends : (a = u ∧ b = m) ∨ (a = m ∧ b = u) := by dsimp [u]; omega
      have um : u < m := by omega
      have hu := P.cover.mem_iff.mpr (List.mem_range.mpr um)
      have side : (∀ e ∈ pre, e.1 < u) ∨ (∀ e ∈ pre, e.2 < u) := by
        rcases ends with ⟨ha,_⟩ | ⟨_,hb⟩
        · exact Or.inl fun e he => ha ▸ (pair e he).1
        · exact Or.inr fun e he => hb ▸ (pair e he).2
      obtain ⟨qs,cov,inc,edge⟩ := path_top_extend hu
        (fun _ h => List.mem_range.mp (P.cover.mem_iff.mp h)) P.ordered
        (fun v h => let ⟨lt,adj⟩ := (P.edges u v).mp h
                    incident_top_unique side lt adj)
      refine ⟨qs,⟨cov.trans cover,inc,?_⟩⟩
      intro i j
      rw [edge,P.edges]
      simp only [Linked,List.mem_append,List.mem_replicate,Prod.mk.injEq]
      grind only
    · refine ⟨[m]::ps,⟨by simpa using cover,?_,?_⟩⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact P.ordered p hp
      · intro i j
        simp only [List.flatMap_cons,steps,List.nil_append,P.edges,Linked,
          List.mem_append,List.mem_replicate,Prod.mk.injEq]
        grind only

/-- Chunks of a path, with the last long chunk retaining the remainder. -/
def pathChunks (p : List Nat) : List (List Nat) :=
  if p.isEmpty then [] else
  if 256 ≤ p.length then p.take 128 :: pathChunks (p.drop 128) else [p]
termination_by p.length
decreasing_by simp; omega

theorem chunks_spec (p : List Nat) :
    (pathChunks p).flatten = p ∧
    ∀ g ∈ pathChunks p, 0 < g.length ∧ g.length < 256 ∧ (128 ≤ g.length ∨ g = p) := by
  rw [pathChunks]
  split
  · simp_all
  · split
    · rename_i big
      obtain ⟨flat,bounds⟩ := chunks_spec (p.drop 128)
      refine ⟨by simp [flat],?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp; omega
      · obtain ⟨lo,hi,large | rfl⟩ := bounds g hg
        · exact ⟨lo,hi,Or.inl large⟩
        · exact ⟨lo,hi,Or.inl (by simp; omega)⟩
    · rename_i long
      simp_all [List.length_pos_iff]
termination_by p.length
decreasing_by simp; omega


namespace RankCount

def words (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | s+1 => (words q s).flatMap (fun w => (List.range q).map (· :: w))

private theorem length_flatMap_fixed (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [h x (by simp),ih (fun a ha => h a (by simp [ha])),Nat.add_comm]

theorem words_length (q s : Nat) : (words q s).length = q^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [words,length_flatMap_fixed _ _ q (by simp),ih,Nat.pow_succ]

theorem mem_words (q s : Nat) (w : List Nat) :
    w ∈ words q s ↔ w.length = s ∧ ∀ a ∈ w, a < q := by
  induction s generalizing w with
  | zero => simp [words]; grind
  | succ s ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words,ih]; grind

theorem words_nodup (q s : Nat) : (words q s).Nodup := by
  induction s with
  | zero => simp [words]
  | succ s ih =>
    change ((words q s).flatMap _).Pairwise (· ≠ ·)
    rw [List.pairwise_flatMap]
    constructor
    · intro w _
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp fun ne eq => ne (List.cons.inj eq).1
    · apply ih.imp
      intro a b ne u hu v hv eq
      subst v
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,eq⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj eq).2.symm

def fac : Nat → Nat
  | 0 => 1
  | s+1 => (s+1)*fac s

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | q+1, s+1 => choose q s + choose q (s+1)

private theorem choose_mul (q s : Nat) :
    choose q (s+1)*(s+1) + choose q s*s = choose q s*q := by
  induction q generalizing s with
  | zero => cases s <;> simp [choose]
  | succ q ih =>
    cases s with
    | zero => have := ih 0; simp [choose] at *; omega
    | succ s =>
      have h := ih s
      have j := ih (s+1)
      simp only [choose]
      grind

theorem choose_fac_le (q s : Nat) : choose q s * fac s ≤ q^s := by
  induction s with
  | zero => simp [choose,fac]
  | succ s ih =>
    have h := choose_mul q s
    calc
      choose q (s+1) * fac (s+1) = (choose q (s+1)*(s+1))*fac s := by rw [fac,Nat.mul_assoc]
      _ ≤ (choose q s*q)*fac s := Nat.mul_le_mul_right _ (by omega)
      _ = (choose q s*fac s)*q := by ac_rfl
      _ ≤ q^(s+1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ ih

private theorem fac_segment (a k : Nat) : fac a * a^k ≤ fac (a+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.add_succ,fac]
    calc
      fac a * (a^k*a) = (fac a*a^k)*a := by ac_rfl
      _ ≤ fac (a+k)*(a+k+1) := Nat.mul_le_mul ih (by omega)
      _ = _ := Nat.mul_comm ..

theorem fac_bound {s : Nat} (hs : 128 ≤ s) : 16^s ≤ fac s := by
  have pos (k : Nat) : 0 < fac k := by
    induction k with
    | zero => decide
    | succ k ih => exact Nat.mul_pos (by omega) ih
  have h1 := fac_segment 32 32
  have h2 := fac_segment 64 64
  have base : 16^128 ≤ fac 128 := by
    calc
      16^128 ≤ 32^32*64^64 := by
        change (2^4)^128 ≤ (2^5)^32*(2^6)^64
        have powers (b i j k x y z : Nat) (hb : 0 < b) (le : i*x ≤ j*y+k*z) :
            (b^i)^x ≤ (b^j)^y*(b^k)^z := by
          rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
          exact Nat.pow_le_pow_right hb le
        exact powers 2 4 5 6 128 32 64 (by decide) (by decide)
      _ ≤ (fac 32 * 32^32)*64^64 :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (pos _))
      _ ≤ fac 64 * 64^64 := Nat.mul_le_mul_right _ h1
      _ ≤ _ := h2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 16 ≤ 128) k))
    (fac_segment 128 k)

theorem collision_constant {s : Nat} (hs : s < 256) :
    (s*(s-1)/2)*8^s ≤ 2^1024 := by
  have a : s ≤ 2^8 := by omega
  have b : s-1 ≤ 2^8 := by omega
  calc
    _ ≤ (2^8*2^8)*((2^3)^s) :=
      Nat.mul_le_mul (Nat.le_trans (Nat.div_le_self ..) (Nat.mul_le_mul a b)) (Nat.le_refl _)
    _ = 2^(8+8+3*s) := by rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem double_nine {s : Nat} (hs : 2 ≤ s) : 2*9^s ≤ 16^s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) k)

theorem moment_constant {s : Nat} (lo : 0 < s) (hi : s < 256) :
    (2^s*2^1024+9^s)*17^s ≤ 4^s*9^s*2^1024 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lo)
  generalize hQ : (2:Nat)^1024 = Q
  have small : 8^k*153 ≤ Q := by
    rw [← hQ]
    calc
      _ ≤ (2^3)^k * 2^8 := Nat.mul_le_mul_left _ (by decide)
      _ = 2^(3*k+8) := by rw [Nat.pow_add,Nat.pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have power := Nat.pow_le_pow_left (by decide : 153 ≤ 34*8) k
  rw [Nat.mul_pow] at power
  have rem : 153^(k+1) ≤ 36^k*Q := by
    rw [Nat.pow_succ]
    calc
      _ ≤ (34^k*8^k)*153 := Nat.mul_le_mul_right _ power
      _ = 34^k*(8^k*153) := Nat.mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k) small
  have main := Nat.mul_le_mul_right (34*Q) (Nat.pow_le_pow_left (by decide : 34 ≤ 36) k)
  rw [Nat.add_mul,Nat.mul_right_comm (2^(k+1)),← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow]
  change 34^(k+1)*Q + 153^(k+1) ≤ 36^(k+1)*Q
  rw [Nat.pow_succ 34,Nat.pow_succ 36]
  clear hQ
  grind only

theorem moment_strict : 2*16^32 < 17^32 := by decide


private def pairs : Nat → Nat
  | 0 => 0
  | s+1 => pairs s + s

private theorem pairs_eq (s : Nat) : pairs s = s*(s-1)/2 := by
  have twice (n : Nat) : pairs n*2 = n*(n-1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pairs,Nat.add_mul,Nat.add_one_sub_one]
      cases n with
      | zero => decide
      | succ n => simp only [Nat.add_one_sub_one] at ih; grind
  have := twice s
  omega

private def collisions (q s : Nat) := (words q s).countP fun w => decide (¬ w.Nodup)

private theorem collision_step (q s : Nat) :
    collisions q (s+1) ≤ collisions q s*q + q^s*s := by
  have agg (ws : List (List Nat)) (hs : ∀ w ∈ ws, w.length = s) :
      (ws.flatMap (fun w => (List.range q).map (· :: w))).countP (fun w => decide (¬ w.Nodup)) ≤
        (ws.countP (fun w => decide (¬ w.Nodup)))*q + ws.length*s := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have rest := ih (fun v hv => hs v (by simp [hv]))
      have hw := hs w (by simp)
      simp only [List.flatMap_cons,List.countP_append,List.length_cons,List.countP_cons]
      by_cases nd : w.Nodup
      · have sub : ((List.range q).filter (fun i => decide (i ∈ w))) ⊆ w := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
        have h := (List.nodup_range.sublist List.filter_sublist).length_le_of_subset sub
        simp only [List.countP_map]
        simp [Function.comp_def,nd,List.countP_eq_length_filter,Nat.succ_mul] at *
        omega
      · simp [List.countP_map,Function.comp_def,nd,Nat.succ_mul] at *; omega
  simpa [collisions,words,words_length] using
    agg (words q s) (fun w h => ((mem_words q s w).mp h).1)

theorem collision_count (q s : Nat) :
    (words q s).countP (fun w => decide (¬ w.Nodup)) ≤ s*(s-1)/2*q^(s-1) := by
  change collisions q s ≤ _
  rw [← pairs_eq]
  induction s with
  | zero => simp [collisions,words,pairs]
  | succ s ih =>
    have step := collision_step q s
    cases s with
    | zero => simp [collisions,words,pairs,Nat.pow_zero] at *
    | succ s =>
      simp only [Nat.add_one_sub_one] at ih ⊢
      have upper := Nat.mul_le_mul_right q ih
      calc
        _ ≤ _ := step
        _ ≤ (pairs (s+1)*q^s)*q + q^(s+1)*(s+1) := Nat.add_le_add_right upper _
        _ = _ := by rw [show pairs (s+1+1) = pairs (s+1)+(s+1) by rfl,Nat.add_mul,Nat.pow_succ]; ac_rfl

def PeakFree (w : List Nat) : Prop :=
  ∀ a b c, [a,b,c] <:+: w → ¬(a < b ∧ c < b)

private theorem peakFree_sub {s t : List Nat} (sub : s <:+: t) (h : PeakFree t) :
    PeakFree s := fun a b c inf => h a b c (inf.trans sub)

-- Removing the greatest letter of a distinct valley leaves another valley.
private theorem strip_max {q : Nat} {w : List Nat} (mem : q ∈ w) (nd : w.Nodup)
    (bound : ∀ x ∈ w, x ≤ q) (free : PeakFree w) :
    ∃ t, (w = q::t ∨ w = t ++ [q]) ∧ t.Nodup ∧ (∀ x ∈ t, x < q) ∧ PeakFree t := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem mem
  have fresh : q ∉ s ++ t := by simp_all [List.nodup_append,List.nodup_cons]; grind
  have less (x) (hx : x ∈ s ++ t) : x < q := by
    have h := bound x (by simp only [List.mem_append,List.mem_cons] at *; grind only)
    have ne : x ≠ q := fun eq => fresh (eq ▸ hx)
    omega
  have sub : (s ++ t).Sublist (s ++ q :: t) := (List.sublist_cons_self q t).append_left s
  have splitEnd (l : List Nat) : l = [] ∨ ∃ r a, l = r ++ [a] := by
    cases e : l.reverse with
    | nil => left; simpa using congrArg List.reverse e
    | cons a r => right; exact ⟨r.reverse,a,by simpa using congrArg List.reverse e⟩
  refine ⟨s ++ t,?_,nd.sublist sub,less,?_⟩
  · rcases splitEnd s with rfl | ⟨r,a,rfl⟩
    · simp
    ·
      cases t with
      | nil => simp
      | cons c t =>
        have ha := less a (by simp)
        have hc := less c (by simp)
        exact False.elim (free a q c ⟨r,t,by simp⟩ ⟨ha,hc⟩)
  · rcases splitEnd s with rfl | ⟨r,a,rfl⟩
    · exact peakFree_sub ⟨[q],[],by simp⟩ free
    ·
      cases t with
      | nil => exact peakFree_sub ⟨[],[q],by simp⟩ free
      | cons c t => exact False.elim (free a q c ⟨r,t,by simp⟩
          ⟨less a (by simp),less c (by simp)⟩)

def valleys : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _+1 => []
  | q+1, 1 => [q] :: valleys q 1
  | q+1, s+2 => valleys q (s+2) ++ (valleys q (s+1)).map (q :: ·) ++
      (valleys q (s+1)).map (· ++ [q])

theorem valleys_length (q s : Nat) : (valleys q s).length = choose q s*2^(s-1) := by
  induction q generalizing s with
  | zero => cases s <;> simp [valleys,choose]
  | succ q ih =>
    match s with
    | 0 => simp [valleys,choose]
    | 1 => simp [valleys,choose,ih,Nat.add_comm]
    | s+2 =>
      simp only [valleys,List.length_append,List.length_map,ih,choose,Nat.add_one_sub_one]
      rw [Nat.pow_succ,Nat.add_mul]
      grind

theorem mem_valleys {q s : Nat} {w : List Nat} (hw : w ∈ words q s)
    (nd : w.Nodup) (free : PeakFree w) : w ∈ valleys q s := by
  obtain ⟨len,bound⟩ := (mem_words ..).mp hw
  clear hw
  induction q generalizing s w with
  | zero =>
    cases w with
    | nil => simpa using len.symm ▸ (show [] ∈ valleys 0 0 by decide)
    | cons a w => have := bound a (by simp); omega
  | succ q ih =>
    by_cases mem : q ∈ w
    · obtain ⟨t,eq,nd',b',pf⟩ := strip_max mem nd (fun x hx => Nat.le_of_lt_succ (bound x hx)) free
      have tl : t.length+1 = s := by rcases eq with h | h <;> simpa [h] using len
      have h := ih nd' pf rfl b'
      rw [← tl]
      cases t with
      | nil => simp [valleys] at *
               grind
      | cons x t =>
        simp only [List.length_cons] at *
        simp only [valleys,List.mem_append,List.mem_map]
        rcases eq with rfl | rfl
        · exact Or.inl (Or.inr ⟨_,h,rfl⟩)
        · exact Or.inr ⟨_,h,rfl⟩
    · have h := ih nd free len (fun x hx => by have := bound x hx; have : x ≠ q := fun e => mem (e ▸ hx); omega)
      match s with
      | 0 => simpa [valleys] using h
      | 1 => simp [valleys,h]
      | s+2 => simp [valleys,h]


private def peakFreeB : List Nat → Bool
  | a::b::c::t => !(decide (a < b ∧ c < b)) && peakFreeB (b::c::t)
  | _ => true

private theorem peakFreeB_spec (w : List Nat) : peakFreeB w ↔ PeakFree w := by
  match w with
  | [] | [_] | [_,_] =>
    simp only [peakFreeB,true_iff]
    intro a b c sub
    have := sub.length_le
    simp at this
  | a::b::c::t =>
    simp only [peakFreeB,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      peakFreeB_spec (b::c::t)]
    constructor
    · rintro ⟨head,tail⟩ i j k h
      rcases List.infix_cons_iff.mp h with ⟨s,eq⟩ | h
      · simp at eq; obtain ⟨rfl,rfl,rfl,_⟩ := eq; exact head
      · exact tail i j k h
    · intro h
      exact ⟨h a b c ⟨[],t,rfl⟩,peakFree_sub ⟨[a],[],by simp⟩ h⟩

private instance (w : List Nat) : Decidable (PeakFree w) :=
  decidable_of_iff (peakFreeB w = true) (peakFreeB_spec w)

def passes (w : List Nat) : Bool := decide (¬ w.Nodup ∨ 128 ≤ w.length ∧ PeakFree w)

theorem valley_count (q s : Nat) :
    ((words q s).filter (fun w => by classical exact decide (w.Nodup ∧ PeakFree w))).length ≤
      choose q s*2^(s-1) := by
  classical
  rw [← valleys_length]
  apply ((words_nodup q s).sublist List.filter_sublist).length_le_of_subset
  intro w hw
  obtain ⟨mem,h⟩ := List.mem_filter.mp hw
  obtain ⟨nd,pf⟩ := of_decide_eq_true h
  exact mem_valleys mem nd pf

private theorem count_split (l : List α) (p a b : α → Bool)
    (h : ∀ x ∈ l, p x → a x ∨ b x) :
    l.countP p ≤ l.countP a + l.countP b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have rest := ih (fun y hy => h y (by simp [hy]))
    have head := h x (by simp)
    simp only [List.countP_cons]; split <;> split <;> split <;> simp_all <;> omega

theorem pass_bound {s q : Nat} (hq : q = 2^1024) (lo : 0 < s) (hi : s < 256) :
    (words q s).countP passes * 9^s ≤ q^s * 2^s := by
  classical
  let ws := words q s
  let rep (w : List Nat) := decide (¬w.Nodup)
  let valley (w : List Nat) := decide (w.Nodup ∧ PeakFree w)
  have cb : ws.countP rep * 8^s ≤ q^s := by
    have c := collision_count q s
    have K : s*(s-1)/2*8^s ≤ q := by rw [hq]; exact collision_constant hi
    calc
      _ ≤ (s*(s-1)/2*q^(s-1))*8^s := Nat.mul_le_mul_right _ c
      _ = (s*(s-1)/2*8^s)*q^(s-1) := by ac_rfl
      _ ≤ q*q^(s-1) := Nat.mul_le_mul_right _ K
      _ = q^s := by simpa [Nat.sub_add_cancel lo,Nat.mul_comm] using (Nat.pow_succ q (s-1)).symm
  clear hq
  have pass := count_split ws passes rep (fun w => decide (128 ≤ s) && valley w) (by
    intro w hw ok
    have len := ((mem_words ..).mp hw).1
    simp [passes,len,rep,valley] at *; grind only)
  by_cases long : 128 ≤ s
  · have vb := valley_count q s
    change ((words q s).filter valley).length ≤ _ at vb
    rw [← List.countP_eq_length_filter] at vb
    have fact := fac_bound long
    have vf : ws.countP valley * 8^s ≤ q^s := by
      calc
        _ ≤ (choose q s*2^(s-1))*8^s := Nat.mul_le_mul_right _ vb
        _ ≤ (choose q s*2^s)*8^s := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        _ = choose q s*16^s := by rw [Nat.mul_assoc,← Nat.mul_pow]
        _ ≤ choose q s*fac s := Nat.mul_le_mul_left _ fact
        _ ≤ _ := choose_fac_le q s
    simp only [long,decide_true,Bool.true_and] at pass
    change ws.countP passes ≤ ws.countP rep + ws.countP valley at pass
    have pass8 := Nat.mul_le_mul_right (8^s) pass
    rw [Nat.add_mul] at pass8
    have p8 : ws.countP passes * 8^s ≤ q^s*2 := by omega
    have both := Nat.mul_le_mul_right (9^s) p8
    have rhs := Nat.mul_le_mul_left (q^s) (double_nine (s := s) (by omega))
    apply Nat.le_of_mul_le_mul_right (c := 8^s) ?_ (Nat.pow_pos (by decide))
    change ws.countP passes * 9^s * 8^s ≤ _
    calc
      _ = ws.countP passes * 8^s * 9^s := by ac_rfl
      _ ≤ _ := both
      _ = q^s*(2*9^s) := Nat.mul_assoc ..
      _ ≤ q^s*16^s := rhs
      _ = _ := by rw [Nat.mul_assoc,← Nat.mul_pow 2 8]
  · simp [long] at pass
    have h := Nat.le_trans (Nat.mul_le_mul_right _ pass) cb
    apply Nat.le_of_mul_le_mul_right (c := 8^s) ?_ (Nat.pow_pos (by decide))
    calc
      _ = (ws.countP passes * 8^s)*9^s := by ac_rfl
      _ ≤ q^s*16^s := Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) s)
      _ = _ := by rw [Nat.mul_assoc,← Nat.mul_pow 2 8]

def mass (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem mass_indicator (xs : List α) (p : α → Bool) (q : Nat) :
    mass xs (fun x => if p x then q else 1) ≤ xs.countP p * q + xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change (if p x then q else 1) + mass xs _ ≤ _
    cases h : p x <;> simp [h,Nat.add_mul] <;> omega

theorem local_moment {s q : Nat} (hq : q = 2^1024) (lo : 0 < s) (hi : s < 256) :
    mass (words q s) (fun w => if passes w then q else 1) * 17^s ≤ q^s*q*4^s := by
  let p := (words q s).countP passes
  let M := mass (words q s) (fun w => if passes w then q else 1)
  have bound : M ≤ p*q+q^s := by simpa [M,p,words_length] using mass_indicator (words q s) passes q
  have pb : p*9^s ≤ q^s*2^s := pass_bound hq lo hi
  have K := moment_constant lo hi
  rw [← hq] at K
  apply Nat.le_of_mul_le_mul_right (c := 9^s) ?_ (Nat.pow_pos (by decide))
  calc
    _ = M*9^s*17^s := by dsimp [M]; ac_rfl
    _ ≤ ((p*q+q^s)*9^s)*17^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)
    _ = ((p*9^s)*q+q^s*9^s)*17^s := by rw [Nat.add_mul,Nat.mul_right_comm p]
    _ ≤ ((q^s*2^s)*q+q^s*9^s)*17^s := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ pb) _)
    _ = q^s*((2^s*q+9^s)*17^s) := by simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    _ ≤ q^s*(4^s*9^s*q) := Nat.mul_le_mul_left _ K
    _ = _ := by ac_rfl


private theorem mass_mono (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons x l ih => exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem mass_const (xs : List α) (c : Nat) : mass xs (fun _ => c) = xs.length*c := by
  simp [mass,List.map_const',List.sum_replicate_nat]

private theorem mass_scale (xs : List α) (f : α → Nat) (c : Nat) :
    mass xs (fun x => f x*c) = mass xs f*c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass] at ih ⊢; rw [ih,Nat.add_mul]

private theorem mass_flatMap (xs : List α) (f : α → List β) (g : β → Nat) :
    mass (xs.flatMap f) g = mass xs (fun x => mass (f x) g) := by
  induction xs <;> simp_all [mass]

private theorem mass_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  have add (a b : β → Nat) : mass ys (fun y => a y + b y) = mass ys a + mass ys b := by
    induction ys <;> simp_all [mass]; omega
  induction xs with
  | nil => simp [mass,List.map_const',List.sum_replicate_nat]
  | cons x xs ih =>
    change mass ys (f x) + mass xs _ = mass ys (fun y => f x y + mass xs (fun z => f z y))
    rw [add,ih]

/-- All tuples of rank words with the prescribed group lengths. -/
def blocks (q : Nat) : List (List Nat) → List (List (List Nat))
  | [] => [[]]
  | g::gs => (words q g.length).flatMap fun w => (blocks q gs).map (w :: ·)

def failures (b : List (List Nat)) := b.countP (fun w => !(passes w))

private def weight (q : Nat) (w : List Nat) :=
  q^(w.length-1)*(if passes w then q else 1)

private def productWeight (q : Nat) (b : List (List Nat)) := (b.map (weight q)).prod

private theorem block_moment {q : Nat} (hq : q = 2^1024) (gs : List (List Nat))
    (bounds : ∀ g ∈ gs, 0 < g.length ∧ g.length < 256) :
    mass (blocks q gs) (productWeight q) * 17^gs.flatten.length ≤
    q^gs.flatten.length * q^gs.flatten.length * 4^gs.flatten.length := by
  induction gs with
  | nil => simp [blocks,mass,productWeight]
  | cons g gs ih =>
    let s := g.length
    have ⟨lo,hi⟩ := bounds g (by simp)
    have rest := ih (fun t ht => bounds t (by simp [ht]))
    have localBound := local_moment hq lo hi
    have single : mass (words q s) (weight q) * 17^s ≤ q^s*q^s*4^s := by
      have form : mass (words q s) (weight q) =
          mass (words q s) (fun w => if passes w then q else 1)*q^(s-1) := by
        rw [← mass_scale]; apply congrArg List.sum; apply List.map_congr_left
        intro w hw
        simp only [weight,((mem_words ..).mp hw).1,Nat.mul_comm]
      rw [form,Nat.mul_right_comm _ (q^(s-1))]
      have scaled := Nat.mul_le_mul_right (q^(s-1)) localBound
      have back : q*q^(s-1) = q^s := by
        simpa [Nat.sub_add_cancel lo,Nat.mul_comm,s] using (Nat.pow_succ q (s-1)).symm
      calc
        _ ≤ _ := scaled
        _ = q^s*(q*q^(s-1))*4^s := by dsimp [s]; ac_rfl
        _ = _ := by rw [back]
    have factor : mass (blocks q (g::gs)) (productWeight q) =
        mass (words q s) (weight q) * mass (blocks q gs) (productWeight q) := by
      rw [blocks,mass_flatMap,← mass_scale]
      apply congrArg List.sum; apply List.map_congr_left
      intro w _
      simpa [mass,productWeight,List.map_map,Function.comp_def,Nat.mul_comm] using
        mass_scale (blocks q gs) (productWeight q) (weight q w)
    rw [factor,List.flatten_cons,List.length_append]
    simp only [Nat.pow_add]
    calc
      _ = (mass (words q s) (weight q)*17^s) *
          (mass (blocks q gs) (productWeight q)*17^gs.flatten.length) := by dsimp [s]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul single rest
      _ = _ := by dsimp [s]; ac_rfl

def project (w : List Nat) (gs : List (List Nat)) := gs.map (List.map (w.getD · 0))

private theorem project_mem {m q : Nat} {w : List Nat} (hw : w ∈ words q m)
    (gs : List (List Nat)) (dom : ∀ i ∈ gs.flatten, i < m) :
    project w gs ∈ blocks q gs := by
  obtain ⟨len,bound⟩ := (mem_words ..).mp hw
  induction gs with
  | nil => simp [project,blocks]
  | cons g gs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨g.map (w.getD · 0), (mem_words ..).mpr ⟨by simp,?_⟩,List.mem_map_of_mem (ih ?_)⟩
    · intro a ha; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have valid : i < w.length := len ▸ dom i (by simp [hi])
      exact bound _ (by simp [List.getD_eq_getElem?_getD,valid])
    · intro i hi; exact dom i (by simp [hi])

private theorem project_injective {q m : Nat} {x y : List Nat} (hx : x ∈ words q m)
    (hy : y ∈ words q m) {gs : List (List Nat)} (cov : gs.flatten.Perm (List.range m))
    (eq : project x gs = project y gs) : x = y := by
  have len := ((mem_words ..).mp hx).1
  have len' := ((mem_words ..).mp hy).1
  apply List.ext_getElem (by omega)
  intro i hi hj
  have inside := cov.mem_iff.mpr (List.mem_range.mpr (len ▸ hi))
  obtain ⟨g,hg,mem⟩ := List.mem_flatten.mp inside
  have same := List.map_inj_left.mp eq g hg
  have at_i := List.map_inj_left.mp same i mem
  simpa [List.getD_eq_getElem?_getD,hi,hj] using at_i

def bad (m : Nat) (gs : List (List Nat)) (w : List Nat) : Bool :=
  decide (32768*failures (project w gs) ≤ m)

private theorem weight_formula {q : Nat} (b : List (List Nat))
    (h : ∀ w ∈ b, 0 < w.length) :
    productWeight q b = q^(b.flatten.length-failures b) := by
  induction b with
  | nil => simp [productWeight,failures]
  | cons w b ih =>
    have bnd : failures b ≤ b.flatten.length := by
      have := List.countP_le_length (p := fun w : List Nat => !(passes w)) (l := b)
      have L (l : List (List Nat)) (nz : ∀ x ∈ l, 0 < x.length) : l.length ≤ l.flatten.length := by
        induction l with
        | nil => simp
        | cons x l ih =>
          have := ih (fun y hy => nz y (by simp [hy]))
          have := nz x (by simp)
          simp only [List.length_cons,List.flatten_cons,List.length_append]; omega
      exact Nat.le_trans this (L b (fun x hx => h x (by simp [hx])))
    have hw := h w (by simp)
    change weight q w * productWeight q b = _
    rw [ih (fun x hx => h x (by simp [hx]))]
    cases hp : passes w <;> simp only [weight,hp,failures,List.countP_cons,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      Nat.mul_one,List.flatten_cons,List.length_append] at *
    · rw [← Nat.pow_add]; congr 1; omega
    · rw [← Nat.pow_succ,← Nat.pow_add]; congr 1; omega


private theorem mass_count (xs : List α) (p : α → Bool) (c : Nat) :
    mass xs (fun x => if p x then c else 0) = xs.countP p*c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    cases h : p x <;> simp [mass] at ih <;> simp [mass,h,ih,Nat.add_mul,Nat.add_comm]

private theorem pos_of_power {q b k : Nat} (e : q = b^k) (h : 0 < b) : 0 < q := by
  rw [e]; exact Nat.pow_pos h

private theorem bad_bound {m q : Nat} (hq : q = 2^1024) (gs : List (List Nat))
    (cov : gs.flatten.Perm (List.range m)) (bounds : ∀ g ∈ gs, 0 < g.length ∧ g.length < 256) :
    (words q m).countP (bad m gs) * q^(m-m/32768) * 17^m ≤ q^m*q^m*4^m := by
  classical
  have pos : 0 < q := pos_of_power hq (by decide : 0 < 2)
  let W := q^(m-m/32768)
  let chosen := (words q m).filter (bad m gs)
  let images := chosen.map (fun w => project w gs)
  have len : gs.flatten.length = m := by simpa using cov.length_eq
  have arena := block_moment hq gs bounds
  rw [len] at arena
  have nd : images.Nodup := by
    apply List.pairwise_map.mpr
    apply ((words_nodup q m).sublist (List.filter_sublist (p := bad m gs))).imp_of_mem
    intro a b ha hb ne eq
    exact ne (project_injective (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 cov eq)
  let high (b : List (List Nat)) := decide (W ≤ productWeight q b)
  have subset : images ⊆ (blocks q gs).filter high := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    obtain ⟨mem,small⟩ := List.mem_filter.mp hw
    apply List.mem_filter.mpr
    refine ⟨project_mem mem _ (fun i hi => List.mem_range.mp (cov.mem_iff.mp hi)),?_⟩
    apply decide_eq_true
    rw [weight_formula]
    · have total : (project w gs).flatten.length = m := by
        simpa [project,List.length_flatten,List.map_map,Function.comp_def] using len
      rw [total]
      exact Nat.pow_le_pow_right pos (by have := of_decide_eq_true small; omega)
    · intro x hx; obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
      simpa using (bounds _ hg).1
  have cnt := nd.length_le_of_subset subset
  simp only [images,List.length_map,chosen,← List.countP_eq_length_filter] at cnt
  have pay := mass_mono (blocks q gs) (f := fun x => if high x then W else 0) (g := productWeight q)
    (by intro x _; split
        next h => exact of_decide_eq_true h
        next => exact Nat.zero_le _)
  rw [mass_count] at pay
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right W cnt) pay)) arena

private theorem union_strict {m q : Nat} (hq : q = 2^1024) (pos : 0 < m) :
    q^(m/32768)*16^m < 17^m := by
  apply (Nat.pow_lt_pow_iff_left (n := 32) (by decide)).mp
  have ex : 1024*((m/32768)*32) ≤ m := by omega
  have combine {a b k : Nat} (eq : a = b^k) (u v : Nat) : (a^u)^v = b^(k*(u*v)) := by
    rw [eq,Nat.pow_mul b, Nat.pow_mul (b^k)]
  have small : (q^(m/32768))^32 ≤ 2^m := by
    calc
      _ = _ := combine hq _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) ex
  rw [Nat.mul_pow]
  calc
    _ ≤ 2^m*(16^m)^32 := Nat.mul_le_mul_right _ small
    _ = (2*16^32)^m := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm m]
    _ < (17^32)^m := Nat.pow_lt_pow_left moment_strict (by omega)
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm m]

theorem exists_good_word {m q : Nat} (hq : q = 2^1024) (pos : 0 < m)
    (families : List (List (List Nat))) (count : families.length ≤ 4^m)
    (cover : ∀ gs ∈ families, gs.flatten.Perm (List.range m))
    (bounds : ∀ gs ∈ families, ∀ g ∈ gs, 0 < g.length ∧ g.length < 256) :
    ∃ w ∈ words q m, ∀ gs ∈ families, m < 32768*failures (project w gs) := by
  classical
  have qpos : 0 < q := pos_of_power hq (by decide : 0 < 2)
  apply Classical.byContradiction
  intro h
  have allBad (w) (hw : w ∈ words q m) : 1 ≤ mass families (fun gs => if bad m gs w then 1 else 0) := by
    rw [mass_count,Nat.mul_one]
    apply List.countP_pos_iff.mpr
    exact Classical.byContradiction fun none => h ⟨w,hw,fun gs hg => by
      have nb : ¬ bad m gs w := fun ok => none ⟨gs,hg,ok⟩
      simp [bad] at nb; exact nb⟩
  have all := mass_mono _ allBad
  rw [mass_const,words_length,Nat.mul_one,mass_swap] at all
  let C := q^(m-m/32768)*17^m
  have upper := mass_mono families (f := fun gs => (words q m).countP (bad m gs)*C)
    (g := fun _ => q^m*q^m*4^m) (by
      intro gs hg
      simpa only [C,← Nat.mul_assoc] using bad_bound hq gs (cover gs hg) (bounds gs hg))
  rw [mass_const,mass_scale] at upper
  simp only [mass_count,Nat.mul_one] at all
  have joint := Nat.le_trans (Nat.mul_le_mul_right C all)
    (Nat.le_trans upper (Nat.mul_le_mul_right _ count))
  have eq : 4^m*(q^m*q^m*4^m) = q^m*(q^m*16^m) := by
    rw [show (16:Nat)^m = 4^m*4^m by rw [← Nat.mul_pow]]; ac_rfl
  rw [eq] at joint
  have small := Nat.le_of_mul_le_mul_left joint (Nat.pow_pos qpos)
  let t := m/32768
  have splitPow : q^m = q^(m-t)*q^t := by rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.div_le_self ..)]
  change q^(m-t)*17^m ≤ q^m*16^m at small
  conv at small => rhs; rw [splitPow,Nat.mul_assoc]
  exact (Nat.not_le_of_gt (union_strict hq pos))
    (Nat.le_of_mul_le_mul_left small (Nat.pow_pos qpos))

end RankCount


private theorem edge_compatible {es : List (Nat × Nat)} (ord : es.Pairwise LayerEdgeOrder)
    {a b : Nat × Nat} (ha : a ∈ es) (hb : b ∈ es) :
    a = b ∨ (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2) := by
  induction es with
  | nil => simp at ha
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · rcases head _ hb' with eq | lt
      · exact Or.inl eq
      · exact Or.inr (Or.inl lt)
    · rcases head _ ha' with eq | lt
      · exact Or.inl eq.symm
      · exact Or.inr (Or.inr lt)
    · exact ih tail ha' hb'

private theorem count_mono (l : List α) (p q : α → Bool)
    (h : ∀ e ∈ l, p e → q e) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have t := ih (fun x hx => h x (by simp [hx]))
    have f := h e (by simp)
    cases a : p e <;> cases b : q e <;> simp_all <;> omega

private theorem use_lt_of_neighbors (es : List (Nat × Nat)) (r : Nat) (rank : Nat → Nat)
    (ord : es.Pairwise LayerEdgeOrder) (cap : ∀ i, layerUse i es ≤ 3^(rank i))
    (smaller : ∀ j, j ≠ r → Linked es r j → rank j < rank r) :
    layerUse r es < 3^(rank r) := by
  let left (i : Nat) := es.countP (fun e => e.1 == i)
  let right (i : Nat) := es.countP (fun e => e.2 == i)
  have C i : left i + right i ≤ 3^(rank i) := cap i
  have compatible := @edge_compatible es ord
  by_cases loop : (r,r) ∈ es
  · have eq := List.countP_congr (l := es) (p := fun e => e.1 == r) (q := fun e => e.2 == r)
    have same : left r = right r := by
      apply eq; intro e he
      have h := compatible he loop
      rcases h with h | h | h <;> simp_all <;> omega
    have odd (n : Nat) : 3^n % 2 = 1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ,Nat.mul_mod]; simp [ih]
    change left r + right r < _
    have := odd (rank r); have := C r; omega
  · have pow (j) (h : rank j < rank r) : 3 * 3^(rank j) ≤ 3^(rank r) := by
      rw [Nat.mul_comm,← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) h
    have L : 3*left r ≤ 3^(rank r) := by
      by_cases ex : ∃ j, (r,j) ∈ es
      · obtain ⟨j,hj⟩ := ex
        have ne : j ≠ r := fun e => loop (e ▸ hj)
        have le : left r ≤ right j := count_mono es _ _ (by
          intro e he match_r; have h := compatible he hj
          simp only [beq_iff_eq] at *
          rcases h with eq | h | h <;> simp_all <;> omega)
        have := pow j (smaller j ne (Or.inl hj)); have := C j; omega
      · have zero : left r = 0 := List.countP_eq_zero.mpr (by
          intro e he; cases e with | mk x y => simp; exact fun eq => ex ⟨y,eq ▸ he⟩)
        simp [zero]
    have R : 3*right r ≤ 3^(rank r) := by
      by_cases ex : ∃ j, (j,r) ∈ es
      · obtain ⟨j,hj⟩ := ex
        have ne : j ≠ r := fun e => loop (e ▸ hj)
        have le : right r ≤ left j := count_mono es _ _ (by
          intro e he match_r; have h := compatible he hj
          simp only [beq_iff_eq] at *
          rcases h with eq | h | h <;> simp_all <;> omega)
        have := pow j (smaller j ne (Or.inr hj)); have := C j; omega
      · have zero : right r = 0 := List.countP_eq_zero.mpr (by
          intro e he; cases e with | mk x y => simp; exact fun eq => ex ⟨x,eq ▸ he⟩)
        simp [zero]
    have pos : 0 < 3^(rank r) := Nat.pow_pos (by decide)
    change left r+right r < _
    omega

private theorem endpoints {e : Nat × Nat} {p : List Nat} (he : e ∈ steps p) :
    e.1 ∈ p ∧ e.2 ∈ p := by
  match p with
  | [] | [_] => simp [steps] at he
  | a::b::p =>
    rcases List.mem_cons.mp he with rfl | h
    · simp
    · obtain ⟨l,r⟩ := endpoints h
      exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r⟩

private theorem same_path {ps : List (List Nat)} (nd : ps.flatten.Nodup)
    {p s : List Nat} (hp : p ∈ ps) (hs : s ∈ ps) {i : Nat} (hi : i ∈ p) (hj : i ∈ s) : p = s := by
  induction ps with
  | nil => simp at hp
  | cons g ps ih =>
    obtain ⟨_,rest,apart⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hs with rfl | hs'
    · rfl
    · exact False.elim (apart i hi i (List.mem_flatten.mpr ⟨s,hs',hj⟩) rfl)
    · exact False.elim (apart i hj i (List.mem_flatten.mpr ⟨p,hp',hi⟩) rfl)
    · exact ih rest hp' hs'

private theorem neighbor_in_path {m es ps} (P : PathPartition m es ps)
    {p : List Nat} (hp : p ∈ ps) {i j : Nat} (hi : i ∈ p) (ne : j ≠ i) (linked : Linked es i j) :
    j ∈ p := by
  have nd := P.cover.nodup_iff.mpr List.nodup_range
  by_cases less : i < j
  · obtain ⟨s,hs,edge⟩ := List.mem_flatMap.mp ((P.edges i j).mpr ⟨less,linked⟩)
    obtain ⟨src,dst⟩ := endpoints edge
    exact same_path nd hs hp src hi ▸ dst
  · obtain ⟨s,hs,edge⟩ := List.mem_flatMap.mp ((P.edges j i).mpr ⟨by omega,linked.symm⟩)
    obtain ⟨src,dst⟩ := endpoints edge
    exact same_path nd hs hp dst hi ▸ src


private theorem two_neighbors {es : List (Nat × Nat)} (ord : es.Pairwise LayerEdgeOrder)
    {x v z j : Nat} (xz : x ≠ z) (xv : Linked es v x) (zv : Linked es v z)
    (jv : Linked es v j) : j = x ∨ j = z := by
  have src {a b c : Nat} (h : (a,b) ∈ es) (k : (a,c) ∈ es) : b = c := by
    have := edge_compatible ord h k; simp at this; exact this
  have dst {a b c : Nat} (h : (b,a) ∈ es) (k : (c,a) ∈ es) : b = c := by
    have := edge_compatible ord h k; simp at this; exact this
  rcases xv with h | h <;> rcases zv with k | k <;> rcases jv with t | t <;> solve
    | exact False.elim (xz (src h k))
    | exact False.elim (xz (dst h k))
    | exact Or.inl (src t h)
    | exact Or.inl (dst t h)
    | exact Or.inr (src t k)
    | exact Or.inr (dst t k)

private theorem step_of_infix {i j : Nat} {p : List Nat} (h : [i,j] <:+: p) : (i,j) ∈ steps p := by
  obtain ⟨s,t,rfl⟩ := h
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  induction s with
  | nil => simp [steps]
  | cons a s ih =>
    cases s with
    | nil => exact List.mem_cons_of_mem _ ih
    | cons b s => exact List.mem_cons_of_mem _ ih

private theorem nodup_map_separates {r : Nat → Nat} {g : List Nat} (nd : (g.map r).Nodup)
    {i j : Nat} (hi : i ∈ g) (hj : j ∈ g) (ne : i ≠ j) : r i ≠ r j := by
  induction g with
  | nil => simp at hi
  | cons a g ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hj with rfl | hj'
    · exact False.elim (ne rfl)
    · exact fun e => fresh (List.mem_map.mpr ⟨j,hj',e.symm⟩)
    · exact fun e => fresh (List.mem_map.mpr ⟨i,hi',e⟩)
    · exact ih tail hi' hj'

private theorem group_loss {m es ps} (P : PathPartition m es ps)
    (ord : es.Pairwise LayerEdgeOrder) (rank : Nat → Nat)
    (cap : ∀ i, layerUse i es ≤ 3^(rank i)) {p g : List Nat}
    (hp : p ∈ ps) (hg : g ∈ pathChunks p) (fail : RankCount.passes (g.map rank) = false) :
    ∃ v ∈ g, layerUse v es < 3^(rank v) := by
  classical
  obtain ⟨cover,all⟩ := chunks_spec p
  obtain ⟨lo,_,size⟩ := all g hg
  have inf : g <:+: p := cover ▸ List.infix_of_mem_flatten hg
  simp only [RankCount.passes,decide_eq_false_iff_not,List.length_map] at fail
  have nd : (g.map rank).Nodup := Classical.byContradiction (fun h => fail (Or.inl h))
  by_cases long : 128 ≤ g.length
  · have peak : ∃ a b c, [a,b,c] <:+: g.map rank ∧ a < b ∧ c < b := by
      apply Classical.byContradiction
      intro no; apply fail (Or.inr ⟨long,?_⟩)
      intro a b c sub lt; exact no ⟨a,b,c,sub,lt⟩
    obtain ⟨a,b,c,h,ab,cb⟩ := peak
    obtain ⟨s,sub,eq⟩ := List.infix_map_iff.mp h
    have eq' := eq.symm
    simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at eq'
    obtain ⟨x,_,rfl,rfl,y,_,rfl,rfl,z,_,rfl,rfl,rfl⟩ := eq'
    have mid : y ∈ g := sub.sublist.subset (by simp)
    have triple := sub.trans inf
    have left : [x,y] <:+: p := (show [x,y] <:+: [x,y,z] from ⟨[],[z],rfl⟩).trans triple
    have right : [y,z] <:+: p := (show [y,z] <:+: [x,y,z] from ⟨[x],[],rfl⟩).trans triple
    have hxy := (P.edges x y).mp (List.mem_flatMap.mpr ⟨p,hp,step_of_infix left⟩)
    have hyz := (P.edges y z).mp (List.mem_flatMap.mpr ⟨p,hp,step_of_infix right⟩)
    refine ⟨y,mid,use_lt_of_neighbors es y rank ord cap ?_⟩
    intro j _ adj
    rcases two_neighbors ord (by omega : x ≠ z) hxy.2.symm hyz.2 adj with rfl | rfl
    · exact ab
    · exact cb
  · have whole := size.resolve_left long
    subst p
    cases mx : (g.map rank).max? with
    | none =>
      have empty := List.max?_eq_none_iff.mp mx
      simp at empty; simp [empty] at lo
    | some r =>
      obtain ⟨mem,maximal⟩ := List.max?_eq_some_iff.mp mx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
      refine ⟨v,hv,use_lt_of_neighbors es v rank ord cap ?_⟩
      intro j ne linked
      have hj := neighbor_in_path P hp hv ne linked
      have := maximal _ (List.mem_map_of_mem hj)
      have := nodup_map_separates nd hj hv ne
      omega

def chunks (ps : List (List Nat)) := ps.flatMap pathChunks

theorem chunks_cover (ps : List (List Nat)) : (chunks ps).flatten = ps.flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa only [chunks,List.flatMap_cons,List.flatten_append,(chunks_spec p).1,
      List.flatten_cons,List.append_cancel_left_eq] using ih

private theorem chunks_bounds {ps : List (List Nat)} {g} (h : g ∈ chunks ps) :
    0 < g.length ∧ g.length < 256 := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
  have b := (chunks_spec p).2 g hp
  exact ⟨b.1,b.2.1⟩

private theorem fails_le_sum_loss {m es ps} (P : PathPartition m es ps)
    (ord : es.Pairwise LayerEdgeOrder) (w : List Nat)
    (cap : ∀ i, layerUse i es ≤ 3^(w.getD i 0)) :
    RankCount.failures (RankCount.project w (chunks ps)) ≤
      ((List.range m).map (fun i => 3^(w.getD i 0) - layerUse i es)).sum := by
  let loss i := 3^(w.getD i 0) - layerUse i es
  have per (g) (hg : g ∈ chunks ps) (hf : RankCount.passes (g.map (w.getD · 0)) = false) :
      1 ≤ (g.map loss).sum := by
    obtain ⟨p,hp,hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨v,hv,lt⟩ := group_loss P ord _ cap hp hg hf
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hv
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,loss]; omega
  have total (gs : List (List Nat)) (sub : gs ⊆ chunks ps) :
      RankCount.failures (RankCount.project w gs) ≤ (gs.flatten.map loss).sum := by
    induction gs with
    | nil => simp [RankCount.failures,RankCount.project]
    | cons g gs ih =>
      have rest := ih (fun x hx => sub (List.mem_cons_of_mem g hx))
      have first := per g (sub (by simp))
      cases h : RankCount.passes (g.map (w.getD · 0)) <;>
        simp only [RankCount.failures,RankCount.project,List.map_cons,List.countP_cons,
          h,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.flatten_cons,
          List.map_append,List.sum_append] at * <;> first | omega | grind only
  have eq := (P.cover.map loss).sum_nat
  simpa only [chunks_cover,eq] using total (chunks ps) (fun _ h => h)


private noncomputable def pathsFor (m : Nat) (es : List (Nat × Nat)) : List (List Nat) := by
  classical exact if h : ∃ ps, PathPartition m es ps then h.choose else
    (List.range m).map (fun i => [i])

private theorem pathsFor_spec {m es} (h : ∃ ps, PathPartition m es ps) :
    PathPartition m es (pathsFor m es) := by
  simpa [pathsFor,h] using h.choose_spec

private theorem pathsFor_cover (m es) : (pathsFor m es).flatten.Perm (List.range m) := by
  classical
  by_cases h : ∃ ps, PathPartition m es ps
  · exact (pathsFor_spec h).cover
  · simp only [pathsFor,h,↓reduceDIte]
    generalize List.range m = l
    induction l <;> simp_all

private theorem sum_layer_use {m : Nat} (es : List (Nat × Nat))
    (dom : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    ((List.range m).map (fun i => layerUse i es)).sum = 2*es.length := by
  have add (l : List Nat) (f g : Nat → Nat) :
      (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
    induction l <;> simp_all; omega
  have one (f : Nat × Nat → Nat) (bound : ∀ e ∈ es, f e < m) :
      RankCount.mass (List.range m) (fun i => es.countP (fun e => f e == i)) = es.length := by
    let test (i : Nat) (e : Nat × Nat) := if f e == i then 1 else 0
    have eq (i) : RankCount.mass es (test i) = es.countP (fun e => f e == i) := by
      simpa only [Nat.mul_one] using RankCount.mass_count es (fun e => f e == i) 1
    simp only [← eq]
    rw [RankCount.mass_swap]
    have single (e) (he : e ∈ es) : RankCount.mass (List.range m) (fun i => test i e) = 1 := by
      simp only [test,RankCount.mass_count,Nat.mul_one]
      change (List.range m).countP (fun i => f e == i) = 1
      have flip : (fun i => f e == i) = (fun i => i == f e) := by funext i; simp [BEq.comm]
      rw [flip,← List.count_eq_countP]
      simp [List.count_range,bound _ he]
    change (es.map (fun y => RankCount.mass (List.range m) (fun x => test x y))).sum = _
    rw [List.map_congr_left single,List.map_const',List.sum_replicate_nat,Nat.mul_one]
  unfold layerUse
  rw [add,show 2*es.length = es.length+es.length by omega]
  exact congrArg (fun x => x + _) (one Prod.fst (fun e he => (dom e he).1)) |>.trans
    (congrArg (es.length + ·) (one Prod.snd (fun e he => (dom e he).2)))

private theorem total_defect {m : Nat} {w : List Nat} (len : w.length = m)
    (es : List (Nat × Nat)) (dom : ∀ e ∈ es, e.1 < m ∧ e.2 < m)
    (cap : ∀ i, layerUse i es ≤ 3^(w.getD i 0)) :
    ((List.range m).map (fun i => 3^(w.getD i 0) - layerUse i es)).sum =
    (w.map (fun r => 3^r)).sum - 2*es.length := by
  have account (l : List Nat) :
      (l.map (fun i => 3^(w.getD i 0) - layerUse i es)).sum + (l.map (fun i => layerUse i es)).sum =
      (l.map (fun i => 3^(w.getD i 0))).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons]; have := cap i; omega
  have tab : (List.range m).map (fun i => w.getD i 0) = w := by
    apply List.ext_getElem (by simp [len])
    intro i hi hj; simp [List.getD_eq_getElem?_getD,hj]
  have eq := congrArg (fun l : List Nat => (l.map (fun r => 3^r)).sum) tab
  simp only [List.map_map,Function.comp_def] at eq
  have H := account (List.range m)
  rw [sum_layer_use es dom,eq] at H
  omega

/-- Number of failed groups for a support and a finite rank assignment. -/
noncomputable def failedGroups {m q : Nat} (support : List (Nat × Nat)) (word : Fin m → Fin q) :=
  RankCount.failures (RankCount.project (List.ofFn (fun i => (word i).val))
    (chunks (pathsFor m support)))

theorem exists_simultaneous_failures {m q : Nat} (hq : q = 2^1024) (pos : 0 < m) :
    ∃ word : Fin m → Fin q, ∀ s ∈ layerSupports m, m < 32768 * failedGroups s word := by
  let groups s := chunks (pathsFor m s)
  let families := (layerSupports m).map groups
  obtain ⟨w,hw,good⟩ := RankCount.exists_good_word hq pos families
    (by simp [families,layerSupports_length])
    (by intro gs hg; obtain ⟨s,_,rfl⟩ := List.mem_map.mp hg
        simpa [groups,chunks_cover] using pathsFor_cover m s)
    (by intro gs hg; obtain ⟨s,_,rfl⟩ := List.mem_map.mp hg
        exact fun _ h => chunks_bounds h)
  obtain ⟨len,bound⟩ := (RankCount.mem_words ..).mp hw
  let word (i : Fin m) : Fin q := ⟨w[i.val]'(by omega), bound _ (List.getElem_mem _)⟩
  have eq : List.ofFn (fun i => (word i).val) = w := by
    apply List.ext_getElem (by simp [len]); intro i hi hj; simp [word]
  refine ⟨word,fun s hs => ?_⟩
  simpa only [failedGroups,eq] using good (groups s) (List.mem_map_of_mem hs)

/-- A word with a simultaneous defect bound for every twin in its layered permutation. -/
theorem exists_rank_word {q m : Nat} (hq : q = 2^1024) (pos : 0 < m) :
    ∃ w ∈ RankCount.words q m, ∀ k, HasWeakTwins (layered (w.map (3^·))) k →
      m < 32768*((w.map (3^·)).sum - 2*k) := by
  obtain ⟨word,good⟩ := exists_simultaneous_failures hq pos
  let w := List.ofFn (fun i => (word i).val)
  have hw : w ∈ RankCount.words q m := (RankCount.mem_words ..).mpr ⟨by simp [w],by
    intro a ha; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha; exact (word i).isLt⟩
  refine ⟨w,hw,?_⟩
  intro k ⟨xs,ys,v⟩
  let t := w.map (3^·)
  let es := layerColumns t xs ys
  have len := ((RankCount.mem_words ..).mp hw).1
  obtain ⟨size,ord,domain,budget⟩ := layer_columns_spec v
  change es.length = k at size
  have dom : ∀ e ∈ es, e.1 < m ∧ e.2 < m := by simpa [len] using domain
  have cap (i : Nat) : layerUse i es ≤ 3^(w.getD i 0) := by
    have lim := budget i
    change layerUse i es ≤ t.getD i 0 at lim
    by_cases hi : i < w.length
    · simpa [t,List.getD_eq_getElem?_getD,hi] using lim
    · simp [t,List.getD_eq_getElem?_getD,hi] at lim; simp [lim]
  obtain ⟨runs,expand,positive,strict,_⟩ := compress_columns es ord
  let support := runs.map Prod.fst
  have equiv (e) : e ∈ es ↔ e ∈ support := by
    rw [← expand]
    simp only [List.mem_flatMap,List.mem_replicate,support,List.mem_map]
    constructor
    · rintro ⟨z,hz,_,rfl⟩; exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,Nat.ne_of_gt (positive z hz),rfl⟩
  have inc : support.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) := List.pairwise_map.mpr strict
  have d := fun e he => dom e ((equiv e).mpr he)
  have listed := mem_layerSupports inc d
  have P := pathsFor_spec (exists_path_partition m support (inc.imp Or.inr) d)
  have P' : PathPartition m es (pathsFor m support) := ⟨P.cover,P.ordered,by
    intro i j; rw [P.edges]; simp only [Linked,equiv]⟩
  have losses := fails_le_sum_loss P' ord w cap
  rw [total_defect len es dom cap,size] at losses
  exact Nat.lt_of_lt_of_le (good support listed) (Nat.mul_le_mul_left _ losses)

/-- The pencil-and-paper rank alphabet gives a fixed maximum layer size. -/
theorem ternary_layer_family {q : Nat} (hq : q = 2^1024) :
    LayerDefectFamily (3^(q-1)) := by
  intro m pos
  obtain ⟨w,hw,loss⟩ := exists_rank_word hq pos
  obtain ⟨len,bounds⟩ := (RankCount.mem_words ..).mp hw
  refine ⟨w.map (3^·),by simp [len],?_,loss⟩
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  exact Nat.pow_le_pow_right (by decide) (by have := bounds r hr; omega)

private theorem rank_word_linear_bound {q : Nat} (hq : q = 2^1024) :
    ∀ n, 6*(3^(q-1)) ≤ n → n < 65536*(3^(q-1))*(n-2*wt n) :=
  linear_defect_of_family (Nat.pow_pos (by decide : 0 < 3)) (ternary_layer_family hq)

theorem linear_defect_all_large : ∀ n : Nat, 6 * (3 ^ (2^1024 - 1)) ≤ n →
    n < 65536 * (3 ^ (2^1024 - 1)) * (n - 2 * wt n) := by
  generalize hq : (2:Nat)^1024 = q
  exact rank_word_linear_bound hq.symm

private theorem clear_denominator {n A : Nat} (h : n < 65536*A*(n-2*wt n)) :
    131072*A*wt n < (65536*A-1)*n := by
  let C := 65536*A
  change n < C*(n-2*wt n) at h
  have cap := length_cap ((wt_spec n _).mp (Nat.le_refl _) (List.range n) (List.Perm.refl _))
  simp only [List.length_range] at cap
  have split := congrArg (C * ·) (Nat.sub_add_cancel cap)
  rw [Nat.mul_add] at split
  have positive : 0 < C := by
    by_cases z : C = 0
    · simp [z] at h
    · omega
  have adj := congrArg (· * n) (Nat.sub_add_cancel (show 1 ≤ C from positive))
  rw [Nat.add_mul,Nat.one_mul] at adj
  have twice : 131072*A*wt n = C*(2*wt n) := by dsimp [C]; grind only
  rw [twice]
  change C*(2*wt n) < (C-1)*n
  omega

/-- The strict upper bound on wt, with its denominator cleared in Nat. -/
theorem wt_linear_upper {n : Nat} (hn : 6 * (3 ^ (2^1024 - 1)) ≤ n) :
    (131072 * (3 ^ (2^1024 - 1))) * wt n < (65536 * (3 ^ (2^1024 - 1)) - 1) * n := by
  generalize hq : (2:Nat)^1024 = q at hn ⊢
  exact clear_denominator (A := 3^(q-1)) (rank_word_linear_bound hq.symm n hn)

theorem dgr_conjecture_disproved :
    ∃ N0 C : Nat, 0 < C ∧ ∀ n, N0 ≤ n → n < C * (n - 2 * wt n) :=
  ⟨_,_,Nat.mul_pos (by decide : 0 < 65536) (Nat.pow_pos (by decide : 0 < 3)),linear_defect_all_large⟩

/-- Negation of the natural-number formulation of a sublinear defect. -/
theorem defect_not_sublinear :
    ¬ (∀ c : Nat, 0 < c → ∃ N, ∀ n, N ≤ n → c*(n-2*wt n) ≤ n) := by
  obtain ⟨N₀,C,pos,lower⟩ := dgr_conjecture_disproved
  intro small
  obtain ⟨N,upper⟩ := small C pos
  exact Nat.not_le_of_gt (lower (max N N₀) (Nat.le_max_right ..))
    (upper _ (Nat.le_max_left ..))


end WeakTwins
