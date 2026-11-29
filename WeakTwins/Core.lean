import Std
import Init.Data.Nat.Sqrt.Lemmas

namespace WeakTwins

def IsStrictlyInc (xs : List Nat) := xs.Pairwise (· < ·)
def IsSubseq (p xs : List Nat) := IsStrictlyInc xs ∧ ∀ i ∈ xs, i < p.length
def PosDisjoint (xs ys : List Nat) := ∀ i ∈ xs, i ∉ ys

def shape : List Nat → List Bool
  | a :: b :: rest => decide (a < b) :: shape (b :: rest)
  | _ => []

def values (p xs : List Nat) := xs.map (fun i => p.getD i 0)
def SameUpDown (p xs ys : List Nat) := shape (values p xs) = shape (values p ys)

structure Valid (p : List Nat) (w : Nat) (xs ys : List Nat) : Prop where
  left : IsSubseq p xs
  right : IsSubseq p ys
  apart : PosDisjoint xs ys
  lx : xs.length = w
  ly : ys.length = w
  signs : SameUpDown p xs ys

def HasWeakTwins (p : List Nat) (w : Nat) := ∃ xs ys, Valid p w xs ys
def IsPerm (n : Nat) (p : List Nat) := p.Perm (List.range n)

noncomputable def wt (n : Nat) : Nat := by
  classical
  exact ((List.range (n/2+1)).filter (fun w => ∀ p, IsPerm n p → HasWeakTwins p w)).max?.getD 0

private def Ready (p : List Nat) (s w : Nat) (P : Nat → Prop) :=
  ∃ xs ys, Valid p w xs ys ∧ (∀ i ∈ xs ++ ys, s ≤ i) ∧
    (∀ i ∈ xs.head?, P (p.getD i 0)) ∧ (∀ i ∈ ys.head?, P (p.getD i 0))

private theorem emptyReady (p : List Nat) (s : Nat) (P : Nat → Prop) : Ready p s 0 P := by
  exact ⟨[], [], ⟨⟨.nil, by simp⟩, ⟨.nil, by simp⟩, by simp [PosDisjoint],
    rfl, rfl, rfl⟩, by simp, by simp, by simp⟩

private theorem prependPair {p : List Nat} {s z w i j : Nat} {P Q : Nat → Prop}
    (old : Ready p z w P) (hi : s ≤ i ∧ i < z ∧ i < p.length)
    (hj : s ≤ j ∧ j < z ∧ j < p.length) (neq : i ≠ j)
    (qi : Q (p.getD i 0)) (qj : Q (p.getD j 0))
    (link : ∀ x y, P x → P y → (p.getD i 0 < x ↔ p.getD j 0 < y)) :
    Ready p s (w+1) Q := by
  obtain ⟨xs, ys, v, later, hx, hy⟩ := old
  have L : ∀ k ∈ xs, z ≤ k := fun k hk => later k (List.mem_append_left _ hk)
  have R : ∀ k ∈ ys, z ≤ k := fun k hk => later k (List.mem_append_right _ hk)
  refine ⟨i :: xs, j :: ys, ⟨⟨List.pairwise_cons.mpr ⟨fun k hk => by
    have := L k hk; omega, v.left.1⟩, ?_⟩, ⟨List.pairwise_cons.mpr ⟨fun k hk => by
    have := R k hk; omega, v.right.1⟩, ?_⟩, ?_, by simp [v.lx], by simp [v.ly], ?_⟩,
    ?_, by simpa using qi, by simpa using qj⟩
  · intro k hk; rcases List.mem_cons.mp hk with rfl | h
    · exact hi.2.2
    · exact v.left.2 k h
  · intro k hk; rcases List.mem_cons.mp hk with rfl | h
    · exact hj.2.2
    · exact v.right.2 k h
  · unfold PosDisjoint
    simp only [List.mem_cons]
    have := v.apart
    unfold PosDisjoint at this
    grind
  · have len := v.lx.trans v.ly.symm
    have eq := v.signs
    cases xs <;> cases ys <;> simp_all [SameUpDown, values, shape]
    exact link _ _ hx hy
  · simp only [List.mem_append, List.mem_cons]; grind

private def Split (p : List Nat) (s w : Nat) :=
  ∃ t, Ready p s w (· < t) ∧ Ready p s w (t ≤ ·)

private theorem extendSame {p : List Nat} {s z w t i j : Nat} {Q : Nat → Prop}
    (lo : Ready p z w (· < t)) (hi : Ready p z w (t ≤ ·))
    (bi : s ≤ i ∧ i < z ∧ i < p.length) (bj : s ≤ j ∧ j < z ∧ j < p.length)
    (ne : i ≠ j) (qi : Q (p.getD i 0)) (qj : Q (p.getD j 0))
    (side : (p.getD i 0 < t ↔ p.getD j 0 < t)) : Ready p s (w+1) Q := by
  by_cases h : p.getD i 0 < t
  · exact prependPair hi bi bj ne qi qj (by intros; omega)
  · exact prependPair lo bi bj ne qi qj (by intros; omega)

private theorem five {p : List Nat} {s w : Nat} (nd : p.Nodup) (bound : s+5 ≤ p.length)
    (old : Split p (s+5) w) : Split p s (w+1) := by
  obtain ⟨t, lo, hi⟩ := old
  let B := Fin 5
  let ix (k : B) := s + k.val
  let f (k : B) := p.getD (ix k) 0
  have inj (a b : B) : f a = f b → a = b := by
    intro h
    have h' := (nd.getD_inj (fallback := 0) (i := ix a) (j := ix b)
      (by dsimp [ix]; omega) (by dsimp [ix]; omega)).mp h
    apply Fin.ext; simpa [ix] using h'
  let cmp (a b : B) := decide (f a ≤ f b)
  let l := (List.finRange 5).mergeSort cmp
  have len : l.length = 5 := by simp [l]
  have ord : l.Pairwise (fun a b => cmp a b = true) := List.pairwise_mergeSort
    (by simp [cmp]; omega) (by simp [cmp]; omega) _
  have distinct : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨a,b,c,d,e, hab,hbc,hcd,hde⟩ : ∃ a b c d e : B,
      f a < f b ∧ f b < f c ∧ f c < f d ∧ f d < f e := by
    generalize hl : l = k at len ord distinct
    match k with
    | [a,b,c,d,e] =>
      refine ⟨a,b,c,d,e, ?_⟩
      simp [List.pairwise_cons, cmp] at ord
      simp at distinct
      grind
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at len <;> omega
  have pair (u v : B) (Q : Nat → Prop) (lt : f u < f v)
      (hu : Q (f u)) (hv : Q (f v)) (same : f u < t ↔ f v < t) : Ready p s (w+1) Q := by
    apply extendSame lo hi (i := ix u) (j := ix v) _ _ _ hu hv same
    · dsimp [ix]; omega
    · dsimp [ix]; omega
    · intro h; exact (Nat.ne_of_lt lt) (congrArg (fun k => p.getD k 0) h)
  by_cases h : f b < t
  · by_cases h' : f d < t
    · exact ⟨f c, pair a b _ hab (by omega) (by omega) (by omega),
        pair c d _ hcd (by omega) (by omega) (by omega)⟩
    · exact ⟨f d, pair a b _ hab (by omega) (by omega) (by omega),
        pair d e _ hde (by omega) (by omega) (by omega)⟩
  · exact ⟨f d, pair b c _ hbc (by omega) (by omega) (by omega),
      pair d e _ hde (by omega) (by omega) (by omega)⟩

private theorem blocks {p : List Nat} (nd : p.Nodup) (k s : Nat)
    (bound : s+5*k ≤ p.length) : Split p s k := by
  induction k generalizing s with
  | zero => exact ⟨0, emptyReady .., emptyReady ..⟩
  | succ k ih => exact five nd (by omega) (ih (s+5) (by omega))

theorem fifth_lower (p : List Nat) (nd : p.Nodup) : HasWeakTwins p (p.length/5) := by
  obtain ⟨_, ⟨xs, ys, h, _⟩, _⟩ := blocks nd (p.length/5) 0 (by omega)
  exact ⟨xs, ys, h⟩



/-- Strict monotonicity on the half-open interval [a,b). -/
def MonotoneOn (p : List Nat) (a b : Nat) : Prop :=
  (∀ i j, a ≤ i → i < j → j < b → p.getD i 0 < p.getD j 0) ∨
  (∀ i j, a ≤ i → i < j → j < b → p.getD j 0 < p.getD i 0)

private def InRun (p : List Nat) (a b x : Nat) := ∃ i, a ≤ i ∧ i < b ∧ p.getD i 0 = x

private theorem runLink {p a b i j z w s Q}
    (mono : MonotoneOn p a b) (old : Ready p z w (InRun p z b))
    (bi : s ≤ i ∧ i < z ∧ i < p.length) (bj : s ≤ j ∧ j < z ∧ j < p.length)
    (ai : a ≤ i) (aj : a ≤ j) (ne : i ≠ j)
    (qi : Q (p.getD i 0)) (qj : Q (p.getD j 0)) : Ready p s (w+1) Q := by
  apply prependPair old bi bj ne qi qj
  intro x y ⟨u,hu,ub,ex⟩ ⟨v,hv,vb,ey⟩
  subst x; subst y
  rcases mono with up | dn
  · exact iff_of_true (up _ _ ai (by omega) ub) (up _ _ aj (by omega) vb)
  · have := dn _ _ ai (by omega : i < u) ub
    have := dn _ _ aj (by omega : j < v) vb
    omega

private theorem fillRun {p a b z w} (h : MonotoneOn p a b) (hb : b ≤ p.length)
    (endBound : z ≤ b) (tail : Ready p z w (InRun p z b))
    (k u : Nat) (hu : a ≤ u) (eq : u+2*k = z) :
    Ready p u (w+k) (InRun p u b) := by
  induction k generalizing u with
  | zero => simp_all
  | succ k ih =>
    have rest := ih (u+2) (by omega) (by omega)
    apply runLink h rest (i := u) (j := u+1) <;> try omega
    · exact ⟨u, by omega, by omega, rfl⟩
    · exact ⟨u+1, by omega, by omega, rfl⟩

private theorem monoGroup {p a w k} (nd : p.Nodup)
    (hb : a+2*k+3 ≤ p.length) (h : MonotoneOn p a (a+2*k+3)) (tail : Split p (a+2*k+3) w) :
    Split p a (w+k) := by
  cases k with
  | zero =>
    obtain ⟨t, ⟨xs,ys,v,lv,q,r⟩, ⟨us,vs,v',lv',q',r'⟩⟩ := tail
    exact ⟨t, ⟨xs,ys,v,fun i hi => by have := lv i hi; omega,q,r⟩,
      ⟨us,vs,v',fun i hi => by have := lv' i hi; omega,q',r'⟩⟩
  | succ k =>
    cases k with
    | zero => exact five nd (by omega) (by simpa [Nat.add_assoc] using tail)
    | succ k =>
      let z := a+4+2*k
      let b := z+3
      have eb : a+2*(k+2)+3 = b := by dsimp [b,z]; omega
      rw [eb] at hb h tail
      obtain ⟨t,lo,hi⟩ := tail
      have make (i j : Nat) (bi : z ≤ i ∧ i < b) (bj : z ≤ j ∧ j < b) (ne : i ≠ j)
          (same : p.getD i 0 < t ↔ p.getD j 0 < t) : Ready p z (w+1) (InRun p z b) :=
        extendSame lo hi (i := i) (j := j) (by omega) (by omega) ne
          ⟨i,bi.1,bi.2,rfl⟩ ⟨j,bj.1,bj.2,rfl⟩ same
      have lastPair : Ready p z (w+1) (InRun p z b) := by
        dsimp [b] at make
        by_cases h1 : p.getD z 0 < t ↔ p.getD (z+1) 0 < t
        · apply make z (z+1) <;> omega
        by_cases h2 : p.getD z 0 < t ↔ p.getD (z+2) 0 < t
        · apply make z (z+2) <;> omega
        apply make (z+1) (z+2) <;> omega
      have rest := fillRun h hb (by dsimp [b]; omega) lastPair k (a+4) (by omega) rfl
      have front (i j : Nat) (bi : a ≤ i ∧ i < a+4) (bj : a ≤ j ∧ j < a+4)
          (ne : i ≠ j) (Q : Nat → Prop) (qi : Q (p.getD i 0)) (qj : Q (p.getD j 0)) :
          Ready p a (w+(k+2)) Q := by
        have ha : a+4 ≤ b := by dsimp [b,z]; omega
        have := runLink h rest (s := a) (i := i) (j := j) (by omega) (by omega)
          bi.1 bj.1 ne qi qj
        simpa only [show w+(k+2) = w+1+k+1 by omega] using this
      have ha : a+3 < b := by dsimp [b,z]; omega
      rcases h with up | dn
      · refine ⟨p.getD (a+2) 0, front a (a+1) (by omega) (by omega) (by omega) _ ?_ ?_,
            front (a+2) (a+3) (by omega) (by omega) (by omega) _ (by omega) ?_⟩
        · apply up <;> omega
        · apply up <;> omega
        · exact Nat.le_of_lt (up _ _ (by omega) (by omega) (by omega))
      · refine ⟨p.getD (a+1) 0, front (a+2) (a+3) (by omega) (by omega) (by omega) _ ?_ ?_,
            front a (a+1) (by omega) (by omega) (by omega) _ ?_ (by omega)⟩
        · apply dn <;> omega
        · apply dn <;> omega
        · exact Nat.le_of_lt (dn _ _ (by omega) (by omega) (by omega))



private theorem weaken {p s z w} (hz : s ≤ z) (split : Split p z w) : Split p s w := by
  obtain ⟨t, ⟨xs,ys,h,lb,q,r⟩, ⟨us,vs,h',lb',q',r'⟩⟩ := split
  exact ⟨t, ⟨xs,ys,h,fun i hi => Nat.le_trans hz (lb i hi),q,r⟩,
    ⟨us,vs,h',fun i hi => Nat.le_trans hz (lb' i hi),q',r'⟩⟩

/-- Disjoint consecutive monotone pieces, with the specified position counts. -/
def RunCover (p : List Nat) (s : Nat) : List Nat → Prop
  | [] => s = p.length
  | l :: ls => MonotoneOn p s (s+l) ∧ RunCover p (s+l) ls

def runYield (lengths : List Nat) := (lengths.map (fun l => (l-3)/2)).sum

private theorem coverSize {p ls s} (h : RunCover p s ls) : s+ls.sum = p.length := by
  induction ls generalizing s with
  | nil => simpa [RunCover] using h
  | cons l ls ih => have := ih h.2; simp; omega

private theorem coverSplit {p ls s} (nd : p.Nodup) (h : RunCover p s ls) :
    Split p s (runYield ls) := by
  induction ls generalizing s with
  | nil => exact ⟨0,emptyReady ..,emptyReady ..⟩
  | cons l ls ih =>
    have tail := ih h.2
    have size := coverSize h.2
    have mono := h.1
    simp only [runYield,List.map_cons,List.sum_cons] at *
    by_cases small : l < 3
    · simpa [show l-3 = 0 by omega] using weaken (Nat.le_add_right s l) tail
    · let k := (l-3)/2
      have sub : s+2*k+3 ≤ s+l := by dsimp [k]; omega
      have short : MonotoneOn p s (s+2*k+3) := by
        rcases mono with up | dn
        · left; intros; apply up <;> omega
        · right; intros; apply dn <;> omega
      have := monoGroup nd (by omega) short (weaken sub tail)
      simpa [Nat.add_comm,k] using this

theorem monotone_run_bound {p ls} (nd : p.Nodup) (h : RunCover p 0 ls) :
    HasWeakTwins p (runYield ls) := by
  obtain ⟨_,⟨xs,ys,v,_⟩,_⟩ := coverSplit nd h
  exact ⟨xs,ys,v⟩

private theorem runLoss (ls : List Nat) : ls.sum ≤ 2*runYield ls + 4*ls.length := by
  induction ls with
  | nil => decide
  | cons l ls ih =>
    simp only [runYield,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem few_runs {p ls} (nd : p.Nodup) (h : RunCover p 0 ls) :
    ∃ w, HasWeakTwins p w ∧ p.length ≤ 2*w+4*ls.length := by
  exact ⟨_,monotone_run_bound nd h,by have := runLoss ls; have := coverSize h; omega⟩



def spike (m : Nat) := m :: List.range m

theorem spike_perm (m : Nat) : IsPerm (m+1) (spike m) := by
  unfold IsPerm spike
  rw [List.range_succ]
  exact List.perm_append_comm (l₁ := [m]) (l₂ := List.range m)

private theorem spikeStep {m i j : Nat} (ij : i < j) (hj : j < m+1) :
    (spike m).getD i 0 < (spike m).getD j 0 ↔ i ≠ 0 := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => simp [spike, List.getD_eq_getElem?_getD, show j < m by omega]; omega
    | succ i =>
      simp [spike, List.getD_eq_getElem?_getD, show j < m by omega, show i < m by omega]
      omega

theorem spike_bound {m w : Nat} (hw : 2 ≤ w) (h : HasWeakTwins (spike m) w) :
    2*w ≤ m := by
  obtain ⟨xs,ys,v⟩ := h
  have lx := v.lx
  have ly := v.ly
  match xs, ys with
  | i::j::us, a::b::vs =>
    have ordered := List.pairwise_cons.mp v.left.1
    have ordered' := List.pairwise_cons.mp v.right.1
    have ij := ordered.1 j (by simp)
    have ab := ordered'.1 b (by simp)
    have hj := v.left.2 j (by simp)
    have hb := v.right.2 b (by simp)
    have sign := v.signs
    simp only [SameUpDown,values,List.map_cons,shape,List.cons.injEq,decide_eq_decide] at sign
    have headSign := sign.1
    rw [spikeStep ij (by simpa [spike] using hj),spikeStep ab (by simpa [spike] using hb)] at headSign
    have dis := v.apart i (by simp)
    have ne : i ≠ a := by intro e; apply dis; simp [e]
    have ip : 0 < i := by omega
    have ap : 0 < a := by omega
    let used := (i::j::us) ++ (a::b::vs)
    have unique : used.Nodup := List.nodup_append.mpr
      ⟨v.left.1.imp Nat.ne_of_lt,v.right.1.imp Nat.ne_of_lt,by
        intro x hx y hy he; exact v.apart x hx (he ▸ hy)⟩
    have sub : used ⊆ List.range' 1 m := by
      intro u hu
      rw [List.mem_range'_1]
      rcases List.mem_append.mp hu with hl | hr
      · have bound := v.left.2 u hl
        simp [spike] at bound
        rcases List.mem_cons.mp hl with rfl | ht
        · omega
        · have := ordered.1 u ht; omega
      · have bound := v.right.2 u hr
        simp [spike] at bound
        rcases List.mem_cons.mp hr with rfl | ht
        · omega
        · have := ordered'.1 u ht; omega
    have := unique.length_le_of_subset sub
    simp only [used,List.length_append,List.length_range',lx,ly] at this
    omega
  | [], _ | [_], _ | _, [] | _, [_] => simp at lx ly <;> omega

theorem spike_even (k : Nat) : ¬ HasWeakTwins (spike (2*k+3)) (k+2) := by
  intro h
  have := spike_bound (by omega) h
  omega



/-- Adjacent comparison at position i. -/
def rise (p : List Nat) (i : Nat) := decide (p.getD i 0 < p.getD (i+1) 0)

/-- Count interior turns among the m+1 vertices starting at s. -/
def turns (p : List Nat) (s : Nat) : Nat → Nat
  | 0 | 1 => 0
  | m+2 => (if rise p s = rise p (s+1) then 0 else 1) + turns p (s+1) (m+1)

def extrema (p : List Nat) := turns p 0 (p.length-1)

private def Directed (p : List Nat) (d : Bool) (u v : Nat) :=
  if d then p.getD u 0 < p.getD v 0 else p.getD v 0 < p.getD u 0

private theorem fromDirected {p d a b} (h : ∀ i j, a ≤ i → i < j → j < b → Directed p d i j) :
    MonotoneOn p a b := by
  cases d
  · exact Or.inr h
  · exact Or.inl h

/-- The first piece follows the first edge, allowing a singleton at a turn. -/
private theorem canonicalCover {p : List Nat} (nd : p.Nodup) (m s : Nat)
    (sz : s+m+1 = p.length) :
    ∃ l ls, 0 < l ∧ (∀ i j, s ≤ i → i < j → j < s+l → Directed p (rise p s) i j) ∧
      RunCover p (s+l) ls ∧ ls.length = turns p s m := by
  induction m generalizing s with
  | zero =>
    exact ⟨1,[],by decide,by intros; omega,by simpa [RunCover] using sz,rfl⟩
  | succ m ih =>
    obtain ⟨l,ls,pos,first,tail,cnt⟩ := ih (s+1) (by omega)
    have step : Directed p (rise p s) s (s+1) := by
      have ne : p.getD s 0 ≠ p.getD (s+1) 0 := by
        intro e
        have := (nd.getD_inj (by omega) (by omega)).mp e
        omega
      unfold Directed rise
      split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
    by_cases same : rise p s = rise p (s+1) ∨ m = 0
    · refine ⟨l+1,ls,by omega,?_,by simpa [Nat.add_assoc,Nat.add_comm 1 l] using tail,?_⟩
      · intro i j hi ij hj
        have smallTail : m = 0 → l = 1 := by
          have := coverSize tail; omega
        have relation (u v : Nat) (hu : s+1 ≤ u) (huv : u < v) (hv : v < s+1+l) :
            Directed p (rise p s) u v := by
          rcases same with eq | zero
          · rw [eq]; exact first _ _ hu huv hv
          · have := smallTail zero; omega
        by_cases atStart : i = s
        · subst i
          by_cases next : j = s+1
          · simpa [next] using step
          · have h' := relation (s+1) j (by omega) (by omega) (by omega)
            cases hdir : rise p s <;> simp [Directed,hdir] at step h' ⊢ <;> omega
        · apply relation <;> omega
      · cases m with
        | zero => exact cnt
        | succ m => simpa [turns, same.resolve_right (by omega)] using cnt
    · obtain ⟨diff, nonzero⟩ := not_or.mp same
      refine ⟨1,l::ls,by decide,by intros; omega,⟨fromDirected first,tail⟩,?_⟩
      cases m with
      | zero => contradiction
      | succ m => simp [turns,diff,cnt,Nat.add_comm]

theorem few_extrema (p : List Nat) (nd : p.Nodup) :
    ∃ w, HasWeakTwins p w ∧ p.length ≤ 2*w+4*(extrema p+1) := by
  by_cases h : p.length = 0
  · exact ⟨_, fifth_lower p nd, by omega⟩
  obtain ⟨l,ls,_,first,tail,cnt⟩ := canonicalCover nd (p.length-1) 0 (by omega)
  have cover : RunCover p 0 (l::ls) := ⟨fromDirected first,tail⟩
  obtain ⟨w,hw,bound⟩ := few_runs nd cover
  exact ⟨w,hw,by simpa only [List.length_cons,cnt,extrema] using bound⟩



/- A directed edge on seven value ranks is encoded as 7 * start + finish.
   Each table entry gives two walks of forced time comparisons. -/
private structure Walks where
  start : Nat
  forward : List Nat
  back : List Nat
deriving Inhabited

private def walks : List Walks := [
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨9, [31,41,15], [25,47,9]⟩,
  ⟨2, [22,18,38,11,14], [25,47,2]⟩,
  ⟨3, [29,19,21], [11,37,3]⟩,
  ⟨4, [36,20,28], [12,44,4]⟩,
  ⟨1, [37,27,7], [17,28,9,31,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨9, [31,41,15], [25,47,9]⟩,
  ⟨9, [31,41,15], [25,47,9]⟩,
  ⟨17, [39,20,31,41,23], [33,44,25,47,17]⟩,
  ⟨25, [47,10,30,41,31], [12,44,25]⟩,
  ⟨11, [37,27,29], [19,45,11]⟩,
  ⟨9, [38,34,15], [25,36,20,31,9]⟩,
  ⟨9, [31,12,23,33,15], [25,36,17,39,9]⟩,
  ⟨9, [31,41,15], [25,47,9]⟩,
  ⟨2, [31,41,14], [10,30,26,29,2]⟩,
  ⟨17, [39,20,31,41,23], [33,44,25,47,17]⟩,
  ⟨17, [39,20,31,41,23], [33,44,25,47,17]⟩,
  ⟨3, [30,26,46,19,21], [11,23,33,45,18,36,3]⟩,
  ⟨4, [37,27,28], [12,30,26,43,4]⟩,
  ⟨2, [38,34,14], [10,37,27,29,2]⟩,
  ⟨17, [28,12,23], [33,14,10,39,17]⟩,
  ⟨2, [31,41,14], [10,30,26,29,2]⟩,
  ⟨3, [29,19,21], [11,37,3]⟩,
  ⟨25, [36,20,31], [41,22,18,47,25]⟩,
  ⟨3, [29,17,39,27,30,12,21], [18,38,34,37,3]⟩,
  ⟨3, [29,19,21], [11,37,3]⟩,
  ⟨4, [36,20,28], [12,44,4]⟩,
  ⟨3, [36,20,21], [11,35,13,30,3]⟩,
  ⟨3, [29,19,21], [11,37,3]⟩,
  ⟨3, [29,19,21], [11,37,3]⟩,
  ⟨4, [36,20,28], [12,44,4]⟩,
  ⟨11, [37,27,29], [19,45,11]⟩,
  ⟨4, [36,18,38,13,28], [19,45,4]⟩,
  ⟨4, [36,20,28], [12,44,4]⟩,
  ⟨4, [36,20,28], [12,44,4]⟩,
  ⟨1, [23,4,36,6,29,17,7], [18,35,13,30,1]⟩,
  ⟨1, [23,4,36,17,7], [18,38,1]⟩,
  ⟨4, [36,20,28], [12,44,4]⟩,
  ⟨1, [23,4,15,25,7], [19,45,1]⟩,
  ⟨9, [31,12,44,25,15], [26,46,9]⟩,
  ⟨2, [22,19,45,11,14], [26,46,2]⟩,
  ⟨3, [29,5,43,18,21], [12,44,3]⟩,
  ⟨1, [30,5,43,18,7], [17,28,12,42,11,23,1]⟩,
  ⟨1, [23,4,15,25,7], [17,28,9,31,1]⟩,
  ⟨1, [23,4,15,25,7], [17,28,9,31,1]⟩,
  ⟨1, [23,4,15,25,7], [19,45,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨9, [31,12,23,33,15], [25,36,17,39,9]⟩,
  ⟨17, [39,2,22,33,23], [4,36,17]⟩,
  ⟨3, [29,19,21], [11,37,3]⟩,
  ⟨1, [30,26,7], [17,28,12,23,1]⟩,
  ⟨1, [23,4,15,25,7], [17,28,9,31,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨9, [31,41,15], [25,47,9]⟩,
  ⟨2, [22,18,38,11,14], [25,47,2]⟩,
  ⟨3, [29,19,21], [11,37,3]⟩,
  ⟨4, [36,20,28], [12,44,4]⟩,
  ⟨1, [37,27,7], [17,28,9,31,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩,
  ⟨1, [23,33,7], [17,39,1]⟩]

private def MatchRanks (t u a b c d : Nat) : Prop :=
  a < 7 ∧ b < 7 ∧ c < 7 ∧ d < 7 ∧ a ≠ b ∧ c ≠ d ∧
  a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
  (a < b ↔ c < d) ∧ (a < u ↔ c < u) ∧ (b < t ↔ d < t)

private instance {t u a b c d} : Decidable (MatchRanks t u a b c d) := by
  unfold MatchRanks; infer_instance

private def follows (t u e f : Nat) := decide (MatchRanks t u (e/7) (e%7) (f%7) (f/7))
private def flipEdge (e : Nat) := 7*(e%7)+e/7

private def walk (t u z e : Nat) : List Nat → Bool
  | [] => decide (e = z)
  | f :: fs => follows t u e f && walk t u z f fs

private def checked (t u : Nat) :=
  let c := walks.getD (8*t+u) default
  let f := flipEdge c.start
  decide (c.start < 49 ∧ c.start/7 ≠ c.start%7) &&
    walk t u f c.start c.forward && walk t u c.start f c.back

private theorem allChecked : (List.range 8).all (fun t =>
    (List.range 8).all (fun u => checked t u)) = true := by decide +kernel

private theorem walkProp {t u z} {P : Nat → Prop}
    (step : ∀ e f, follows t u e f = true → P e → P f) (e : Nat) (es : List Nat)
    (start : P e) (ok : walk t u z e es = true) : P z := by
  induction es generalizing e with
  | nil => simpa [show e = z by simpa [walk] using ok] using start
  | cons f fs ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ok
    exact ih f (step e f h1 start) h2

private theorem sevenRanks (g : Nat → Nat)
    (inj : ∀ i j, i < 7 → j < 7 → g i = g j → i = j)
    (t u : Nat) (ht : t < 8) (hu : u < 8) :
    ∃ a b c d, MatchRanks t u a b c d ∧ g a < g b ∧ g c < g d := by
  apply Classical.byContradiction
  intro no
  let P (e : Nat) := g (e/7) < g (e%7)
  have step (e f : Nat) (h : follows t u e f = true) (pe : P e) : P f := by
    have m := of_decide_eq_true h
    have neg : ¬ g (f%7) < g (f/7) := fun bad => no ⟨_,_,_,_,m,pe,bad⟩
    obtain ⟨_,_,ic,id,_,ne,_⟩ := m
    have hne : g (f%7) ≠ g (f/7) := fun eq => ne (inj _ _ ic id eq)
    unfold P; omega
  have cert := List.all_eq_true.mp (List.all_eq_true.mp allChecked t (List.mem_range.mpr ht))
    u (List.mem_range.mpr hu)
  let c := walks.getD (8*t+u) default
  let e := c.start
  let f := flipEdge e
  obtain ⟨⟨he,hn⟩,h1,h2⟩ : (e < 49 ∧ e/7 ≠ e%7) ∧
      walk t u f e c.forward = true ∧ walk t u e f c.back = true := by
    simpa only [checked,Bool.and_eq_true,decide_eq_true_eq,and_assoc,c,e,f] using cert
  have hne : g (e/7) ≠ g (e%7) := fun eq => hn (inj _ _ (by omega) (by omega) eq)
  have hf : P f ↔ ¬ P e := by
    have x : f/7 = e%7 := by dsimp [f,flipEdge]; omega
    have y : f%7 = e/7 := by dsimp [f,flipEdge]; omega
    change g (f/7) < g (f%7) ↔ ¬g (e/7) < g (e%7)
    rw [x,y]; omega
  by_cases h : P e
  · exact (hf.mp (walkProp step e c.forward h h1)) h
  · exact h (walkProp step f c.back (hf.mpr h) h2)


private theorem sortedSeven {p : List Nat} (nd : p.Nodup) {s : Nat} (hb : s+8 ≤ p.length)
    (u : Nat) : ∃ g : Nat → Nat, (∀ i, i < 7 → s ≤ g i ∧ g i < s+8 ∧ p.getD (g i) 0 ≠ u) ∧
    (∀ i j, i < j → j < 7 → p.getD (g i) 0 < p.getD (g j) 0) := by
  classical
  have skip : ∃ k ≤ 7, ∀ j < 8, p.getD (s+j) 0 = u → k = j := by
    by_cases ex : ∃ j < 8, p.getD (s+j) 0 = u
    · obtain ⟨k,hk,eq⟩ := ex
      refine ⟨k,by omega,?_⟩
      intro j hj he
      have := (nd.getD_inj (by omega) (by omega)).mp (eq.trans he.symm)
      omega
    · exact ⟨7,by decide,by grind⟩
  obtain ⟨k,_,hk⟩ := skip
  let ix (i : Fin 7) := s+(if i.val < k then i.val else i.val+1)
  have bounds (i : Fin 7) : s ≤ ix i ∧ ix i < s+8 ∧ p.getD (ix i) 0 ≠ u := by
    dsimp [ix]
    split <;> rename_i h
    · exact ⟨by omega,by omega,fun e => by have := hk i.val (by omega) e; omega⟩
    · exact ⟨by omega,by omega,fun e => by have := hk (i.val+1) (by omega) e; omega⟩
  let v (i : Fin 7) := p.getD (ix i) 0
  have inj (i j : Fin 7) (eq : v i = v j) : i = j := by
    have hi := bounds i
    have hj := bounds j
    have h := (nd.getD_inj (fallback := 0) (i := ix i) (j := ix j) (by omega) (by omega)).mp eq
    apply Fin.ext
    dsimp [ix] at h
    split at h <;> split at h <;> omega
  let le (i j : Fin 7) := decide (v i ≤ v j)
  let l := (List.finRange 7).mergeSort le
  have len : l.length = 7 := by simp [l]
  have distinct : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange _)
  have ord : l.Pairwise (fun a b => le a b = true) := List.pairwise_mergeSort
    (by simp [le]; omega) (by simp [le]; omega) _
  refine ⟨fun i => ix (l.getD i 0),fun i _ => bounds _,?_⟩
  intro i j hij hj
  have hi' : i < l.length := by omega
  have hj' : j < l.length := by omega
  have weak : v l[i] ≤ v l[j] := of_decide_eq_true (List.pairwise_iff_getElem.mp ord i j hi' hj' hij)
  have ne : v l[i] ≠ v l[j] := fun eq => (Nat.ne_of_lt hij) (distinct.getElem_inj.mp (inj _ _ eq))
  change v (l.getD i 0) < v (l.getD j 0)
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',
    List.getElem?_eq_getElem hj',Option.getD_some] using (show v l[i] < v l[j] by omega)

private theorem cutRank (v : Nat → Nat) (z n : Nat)
    (inc : ∀ i j, i < j → j < n → v i < v j) :
    ∃ r ≤ n, ∀ i < n, v i < z ↔ i < r := by
  induction n with
  | zero => exact ⟨0,by omega,by intros; omega⟩
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih (by intros; apply inc <;> omega)
    by_cases below : v n < z
    · refine ⟨n+1,by omega,?_⟩
      intro i hi
      by_cases e : i = n
      · subst i; omega
      · have := inc i n (by omega) (by omega); omega
    · exact ⟨r,by omega,fun i hi => by
        by_cases e : i = n
        · subst i; omega
        · exact h i (by omega)⟩


private theorem prependTwo {p : List Nat} {s z w a b c d : Nat} {P Q : Nat → Prop}
    (old : Ready p z w P) (bounds : s ≤ a ∧ a < b ∧ b < z ∧ s ≤ c ∧ c < d ∧ d < z ∧ z ≤ p.length)
    (apart : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (localSign : p.getD a 0 < p.getD b 0 ↔ p.getD c 0 < p.getD d 0)
    (qa : Q (p.getD a 0)) (qc : Q (p.getD c 0))
    (link : ∀ x y, P x → P y → (p.getD b 0 < x ↔ p.getD d 0 < y)) : Ready p s (w+2) Q := by
  obtain ⟨xs,ys,v,lb,hx,hy⟩ := old
  have L : ∀ k ∈ xs, z ≤ k := fun k hk => lb k (List.mem_append_left _ hk)
  have R : ∀ k ∈ ys, z ≤ k := fun k hk => lb k (List.mem_append_right _ hk)
  have grow {i j : Nat} {l : List Nat} (h : IsSubseq p l) (hl : ∀ k ∈ l, z ≤ k)
      (ij : i < j) (jb : j < z) : IsSubseq p (i::j::l) := by
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun k hk => by have := hl k hk; omega,h.1⟩⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | ht
      · omega
      · have := hl k ht; omega
    · intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | rfl | ht <;> first | omega | exact h.2 k ht
  refine ⟨a::b::xs,c::d::ys,⟨grow v.left L (by omega) (by omega),grow v.right R (by omega) (by omega),
    ?_,by simp [v.lx],by simp [v.ly],?_⟩,?_,by simpa using qa,by simpa using qc⟩
  · have hd := v.apart
    unfold PosDisjoint at hd ⊢
    simp only [List.mem_cons]
    grind only
  · have len := v.lx.trans v.ly.symm
    have eq := v.signs
    cases xs <;> cases ys <;> simp_all [SameUpDown,values,shape]
    exact link _ _ hx hy
  · simp only [List.mem_append,List.mem_cons]; grind only

private theorem avoidPivot {p : List Nat} (nd : p.Nodup) {s w : Nat} (bound : s+8 ≤ p.length)
    (old : Split p (s+8) w) (u : Nat) :
    Ready p s (w+2) (· < u) ∨ Ready p s (w+2) (u < ·) := by
  obtain ⟨t,lo,hi⟩ := old
  obtain ⟨g,ranges,ord⟩ := sortedSeven nd bound u
  let v (i : Nat) := p.getD (g i) 0
  have order (i j : Nat) (hi : i < 7) (hj : j < 7) : v i < v j ↔ i < j := by
    constructor
    · intro h
      by_cases e : i = j
      · subst i; omega
      by_cases lt : j < i
      · have rev : v j < v i := ord _ _ lt hi; omega
      · omega
    · exact fun h => ord _ _ h hj
  have inj (i j : Nat) (hi : i < 7) (hj : j < 7) (eq : g i = g j) : i = j := by
    have eq' : v i = v j := congrArg (fun k => p.getD k 0) eq
    have := order i j hi hj
    have := order j i hj hi
    omega
  obtain ⟨T,hT,tailCut⟩ := cutRank v t 7 ord
  obtain ⟨U,hU,headCut⟩ := cutRank v u 7 ord
  obtain ⟨a,b,c,d,matchR,ab,cd⟩ := sevenRanks g inj T U (by omega) (by omega)
  obtain ⟨ba,bb,bc,bd,_,_,ac,ad,bc',bd',sign,head,tail⟩ := matchR
  have ra := ranges a ba
  have rb := ranges b bb
  have rc := ranges c bc
  have rd := ranges d bd
  have hs := (order a b ba bb).trans (sign.trans (order c d bc bd).symm)
  have heads := (headCut a ba).trans (head.trans (headCut c bc).symm)
  have tails := (tailCut b bb).trans (tail.trans (tailCut d bd).symm)
  have apart : g a ≠ g c ∧ g a ≠ g d ∧ g b ≠ g c ∧ g b ≠ g d :=
    ⟨fun h => ac (inj _ _ ba bc h),fun h => ad (inj _ _ ba bd h),
     fun h => bc' (inj _ _ bb bc h),fun h => bd' (inj _ _ bb bd h)⟩
  have build (Q : Nat → Prop) (qa : Q (v a)) (qc : Q (v c)) : Ready p s (w+2) Q := by
    by_cases side : v b < t
    · apply prependTwo hi (by omega) apart hs qa qc
      change ∀ x y, t ≤ x → t ≤ y → (v b < x ↔ v d < y)
      intros; omega
    · apply prependTwo lo (by omega) apart hs qa qc
      change ∀ x y, x < t → y < t → (v b < x ↔ v d < y)
      intros; omega
  by_cases h : v a < u
  · exact Or.inl (build _ h (heads.mp h))
  · have va : v a ≠ u := ra.2.2
    have vc : v c ≠ u := rc.2.2
    exact Or.inr (build _ (by omega) (by omega))


private theorem readyMono {p s w P Q} (h : Ready p s w P) (imp : ∀ x, P x → Q x) :
    Ready p s w Q := by
  obtain ⟨xs,ys,v,b,hx,hy⟩ := h
  exact ⟨xs,ys,v,b,fun i hi => imp _ (hx _ hi),fun i hi => imp _ (hy _ hi)⟩

private theorem valueBound (p : List Nat) (i : Nat) : p.getD i 0 ≤ p.sum := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases i with
    | zero => simp
    | succ i => simpa [List.getD_eq_getElem?_getD] using
        (Nat.le_trans (ih i) (Nat.le_add_left p.sum a))

private theorem eight {p : List Nat} (nd : p.Nodup) {s w : Nat} (bound : s+8 ≤ p.length)
    (old : Split p (s+8) w) : Split p s (w+2) := by
  apply Classical.byContradiction
  intro no
  have high (u : Nat) : Ready p s (w+2) (u ≤ ·) := by
    induction u with
    | zero =>
      rcases avoidPivot nd bound old 0 with h | h <;> exact readyMono h (by omega)
    | succ u ih =>
      rcases avoidPivot nd bound old u with h | h
      · exact False.elim (no ⟨u,h,ih⟩)
      · exact readyMono h (by omega)
  obtain ⟨xs,_,h,_,hx,_⟩ := high (p.sum+1)
  have len := h.lx
  cases xs with
  | nil => simp at len
  | cons i xs =>
    have := hx i (by simp)
    have := valueBound p i
    omega

private theorem eightBlocks {p : List Nat} (nd : p.Nodup) (k s : Nat)
    (hb : s+8*k ≤ p.length) : Split p s (2*k) := by
  induction k generalizing s with
  | zero => exact ⟨0,emptyReady ..,emptyReady ..⟩
  | succ k ih => exact eight nd (by omega) (ih (s+8) (by omega))

theorem quarter_lower (p : List Nat) (nd : p.Nodup) : HasWeakTwins p (p.length/4) := by
  let k := p.length/8
  by_cases rem : p.length%8 < 4
  · obtain ⟨_,⟨xs,ys,v,_⟩,_⟩ := eightBlocks nd k 0 (by dsimp [k]; omega)
    exact ⟨xs,ys,by simpa [show p.length/4 = 2*k by dsimp [k]; omega] using v⟩
  · have hb : 3+8*k ≤ p.length := by dsimp [k]; omega
    obtain ⟨t,lo,hi⟩ := eightBlocks nd k 3 hb
    have takePair (i j : Nat) (ij : i < j) (hj : j < 3)
        (same : p.getD i 0 < t ↔ p.getD j 0 < t) : HasWeakTwins p (p.length/4) := by
      obtain ⟨xs,ys,v,_⟩ := extendSame lo hi (s := 0) (i := i) (j := j)
        (Q := fun _ => True) (by omega) (by omega) (by omega) trivial trivial same
      exact ⟨xs,ys,by simpa [show p.length/4 = 2*k+1 by dsimp [k]; omega] using v⟩
    by_cases e : p.getD 0 0 < t ↔ p.getD 1 0 < t
    · exact takePair 0 1 (by decide) (by decide) e
    by_cases f : p.getD 0 0 < t ↔ p.getD 2 0 < t
    · exact takePair 0 2 (by decide) (by decide) f
    exact takePair 1 2 (by decide) (by decide) (by omega)



/-- Increasing layers of sizes 2k-1, 2k-3, ..., 1, with decreasing value ranges. -/
def staircase : Nat → List Nat
  | 0 => []
  | k+1 => List.range' (k*k) (2*k+1) ++ staircase k

private def layer (k i : Nat) : Nat :=
  match k with
  | 0 => 0
  | j+1 => if i < 2*j+1 then j else layer j (i-(2*j+1))

private theorem squareStep (k : Nat) : (k+1)*(k+1) = 2*k+1+k*k := by grind

@[simp] theorem staircase_length (k : Nat) : (staircase k).length = k*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [staircase,ih,squareStep]

theorem staircase_perm (k : Nat) : IsPerm (k*k) (staircase k) := by
  induction k with
  | zero => exact List.Perm.refl []
  | succ k ih =>
    unfold IsPerm at *
    rw [staircase, squareStep, Nat.add_comm (2*k+1) (k*k), List.range_add]
    simpa [← List.range'_eq_map_range] using
      (ih.append_left (List.range' (k*k) (2*k+1))).trans List.perm_append_comm

private theorem stairFront {k i : Nat} (h : i < 2*k+1) :
    (staircase (k+1)).getD i 0 = k*k+i := by
  simp [staircase,List.getD_eq_getElem?_getD,List.getElem?_append,h]

private theorem stairTail {k i : Nat} (h : 2*k+1 ≤ i) :
    (staircase (k+1)).getD i 0 = (staircase k).getD (i-(2*k+1)) 0 := by
  simp [staircase,List.getD_eq_getElem?_getD,List.getElem?_append,Nat.not_lt.mpr h]

private theorem stairBounds (k i : Nat) (hi : i < k*k) :
    layer k i < k ∧ (staircase k).getD i 0 < k*k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [squareStep] at hi ⊢
    by_cases h : i < 2*k+1
    · rw [stairFront h]; simp only [layer,h,↓reduceIte]; omega
    · rw [stairTail (by omega)]
      have := ih (i-(2*k+1)) (by omega)
      simp only [layer,h,↓reduceIte]; omega

private theorem stairOrder (k i j : Nat) (ij : i < j) (hj : j < k*k) :
    layer k j ≤ layer k i ∧
    ((staircase k).getD i 0 < (staircase k).getD j 0 ↔ layer k i = layer k j) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    rw [squareStep] at hj
    by_cases h : j < 2*k+1
    · have h' : i < 2*k+1 := by omega
      rw [stairFront h,stairFront h']; simp [layer,h,h',ij]
    · rw [stairTail (by omega : 2*k+1 ≤ j)]
      have bj := stairBounds k (j-(2*k+1)) (by omega)
      by_cases h' : i < 2*k+1
      · rw [stairFront h']; simp only [layer,h,h',↓reduceIte]; omega
      · rw [stairTail (by omega : 2*k+1 ≤ i)]
        simpa only [layer,h,h',↓reduceIte] using
          ih (i-(2*k+1)) (j-(2*k+1)) (by omega) (by omega)

private theorem layerInterval (k r : Nat) : ∃ s, ∀ i, i < k*k → layer k i = r →
    s ≤ i ∧ i < s+(2*r+1) := by
  induction k with
  | zero => exact ⟨0,by intros; omega⟩
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih
    by_cases eq : r = k
    · subst r; refine ⟨0,?_⟩
      intro i hi h
      rw [squareStep] at hi
      by_cases hj : i < 2*k+1
      · omega
      · simp [layer,hj] at h
        have := (stairBounds k (i-(2*k+1)) (by omega)).1; omega
    · refine ⟨2*k+1+s,?_⟩
      intro i hi h
      rw [squareStep] at hi
      by_cases hj : i < 2*k+1
      · simp [layer,hj] at h; omega
      · simp [layer,hj] at h
        have := hs (i-(2*k+1)) (by omega) h
        omega


private abbrev LayerPair := Nat × Nat
private def desc (e f : LayerPair) := e = f ∨ (f.1 < e.1 ∧ f.2 < e.2)
private def uses (r : Nat) (es : List LayerPair) :=
  es.countP (fun e => e.1 == r) + es.countP (fun e => e.2 == r)
private def keep (r : Nat) (e : LayerPair) := decide (e.1 ≠ r ∧ e.2 ≠ r)

private theorem debit (es : List LayerPair) (r q : Nat)
    (cost : ∀ e ∈ es, keep r e = false →
      q ≤ (if e.1 = r then 1 else 0) + (if e.2 = r then 1 else 0)) :
    q*(es.length-(es.filter (keep r)).length) ≤ uses r es := by
  induction es with
  | nil => simp [uses]
  | cons e es ih =>
    have tail := ih (fun f hf => cost f (by simp [hf]))
    have first := cost e (by simp)
    have bound := List.length_filter_le (keep r) es
    simp only [uses,List.countP_cons,beq_iff_eq] at tail ⊢
    by_cases k : keep r e = true
    · simpa [List.filter_cons,k] using (show q*(es.length-(es.filter (keep r)).length) ≤
          ((es.countP fun z => z.1 == r) + (if e.1 = r then 1 else 0)) +
          ((es.countP fun z => z.2 == r) + (if e.2 = r then 1 else 0)) by omega)
    · have f := Bool.eq_false_iff.mpr k
      have h := first f
      simp only [List.filter_cons,f,↓reduceIte,List.length_cons,Bool.false_eq_true]
      rw [show es.length+1-(es.filter (keep r)).length =
        (es.length-(es.filter (keep r)).length)+1 by omega,Nat.mul_add,Nat.mul_one]
      omega

private theorem layerBudget (fuel : Nat) (es : List LayerPair) (budget : List Nat)
    (size : es.length ≤ fuel) (ord : es.Pairwise desc)
    (domain : ∀ e ∈ es, e.1 ∈ budget ∧ e.2 ∈ budget)
    (cap : ∀ r, uses r es ≤ 2*r+1) : es.length ≤ budget.sum := by
  induction fuel generalizing es budget with
  | zero => omega
  | succ fuel ih =>
    cases es with
    | nil => simp
    | cons e es =>
      let r := min e.1 e.2
      let s := max e.1 e.2
      let all := e::es
      let rest := all.filter (keep r)
      have rel (f : LayerPair) (hf : f ∈ all) : desc e f := by
        rcases List.mem_cons.mp hf with rfl | h
        · exact Or.inl rfl
        · exact (List.pairwise_cons.mp ord).1 _ h
      have top := domain e (by simp)
      have hr : r ∈ budget := by dsimp [r]; cases Nat.le_total e.1 e.2 <;> grind
      have hs : s ∈ budget := by dsimp [s]; cases Nat.le_total e.1 e.2 <;> grind
      have elim (f : LayerPair) (hf : f ∈ rest) :
          f.1 ∈ budget ∧ f.2 ∈ budget ∧ f.1 ≠ r ∧ f.2 ≠ r ∧ f.1 ≠ s ∧ f.2 ≠ s := by
        obtain ⟨mem,k⟩ := List.mem_filter.mp hf
        have dom := domain _ mem
        have h := rel _ mem
        simp only [keep,decide_eq_true_eq] at k
        rcases h with eq | lt <;> dsimp [r,s] at * <;> grind
      have sub : rest.Sublist all := List.filter_sublist
      have ord' := ord.sublist sub
      have cap' (i : Nat) : uses i rest ≤ 2*i+1 := by
        have h := cap i
        exact Nat.le_trans (Nat.add_le_add sub.countP_le sub.countP_le) h
      have drop : keep r e = false := by simp [keep,r]; omega
      have len : rest.length ≤ fuel := by
        have := List.length_filter_le (keep r) es
        simp [rest,all,drop]; simp at size; omega
      have sumr := (List.perm_cons_erase hr).sum_nat
      simp only [List.sum_cons] at sumr
      by_cases eq : r = s
      · have de := debit all r 2 (by
          intro f hf hk
          have h := rel f hf
          dsimp [r,s] at eq
          rcases h with h | h
          · subst f; have same : e.1 = e.2 := by omega
            simp [r,same]
          · simp [keep,r] at hk; omega)
        have res := ih rest (budget.erase r) len ord' (by
          intro f hf
          obtain ⟨m,n,h,k,_⟩ := elim f hf
          exact ⟨(List.mem_erase_of_ne h).mpr m,(List.mem_erase_of_ne k).mpr n⟩) cap'
        have capAll : uses r all ≤ 2*r+1 := cap r
        change 2*(all.length-rest.length) ≤ _ at de
        change all.length ≤ _; omega
      · have de := debit all r 1 (by
          intro f hf hk
          simp [keep] at hk
          split <;> split <;> omega)
        have hs' := (List.mem_erase_of_ne (Ne.symm eq)).mpr hs
        have sums := (List.perm_cons_erase hs').sum_nat
        simp only [List.sum_cons] at sums
        have res := ih rest ((budget.erase r).erase s) len ord' (by
          intro f hf
          obtain ⟨m,n,h,k,x,y⟩ := elim f hf
          exact ⟨(List.mem_erase_of_ne x).mpr ((List.mem_erase_of_ne h).mpr m),
            (List.mem_erase_of_ne y).mpr ((List.mem_erase_of_ne k).mpr n)⟩) cap'
        have capAll : uses r all ≤ 2*r+1 := cap r
        have : r < s := by dsimp [r,s] at *; omega
        change 1*(all.length-rest.length) ≤ _ at de
        change all.length ≤ _; omega


private theorem descTrans {a b c : LayerPair} (h : desc a b) (h' : desc b c) : desc a c := by
  rcases h with rfl | h
  · exact h'
  rcases h' with rfl | h'
  · exact Or.inr h
  · exact Or.inr ⟨by omega,by omega⟩

private theorem pairedLayers (p : List Nat) (label : Nat → Nat)
    (step : ∀ i j, i < j → j < p.length → label j ≤ label i ∧
      (p.getD i 0 < p.getD j 0 ↔ label i = label j)) (ps : List LayerPair)
    (hx : IsSubseq p (ps.map Prod.fst))
    (hy : IsSubseq p (ps.map Prod.snd))
    (signs : SameUpDown p (ps.map Prod.fst) (ps.map Prod.snd)) :
    (ps.map (fun z : LayerPair => (label z.1,label z.2))).Pairwise desc := by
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
      have adj : desc ((label e.1,label e.2)) ((label f.1,label f.2)) := by
        by_cases eq : label e.1 = label f.1
        · exact Or.inl (Prod.ext eq (same.mp eq))
        · exact Or.inr ⟨by dsimp; omega,by dsimp; omega⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_,rest⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact adj
      · exact descTrans adj ((List.pairwise_cons.mp rest).1 y h)

private theorem labelledUpper {p : List Nat} {w : Nat} (label : Nat → Nat) (budget : List Nat)
    (step : ∀ i j, i < j → j < p.length → label j ≤ label i ∧
      (p.getD i 0 < p.getD j 0 ↔ label i = label j))
    (labels : ∀ i, i < p.length → label i ∈ budget)
    (interval : ∀ r, ∃ s, ∀ i, i < p.length → label i = r → s ≤ i ∧ i < s+(2*r+1))
    (h : HasWeakTwins p w) : w ≤ budget.sum := by
  obtain ⟨xs,ys,v⟩ := h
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
  have dom (e : LayerPair) (he : e ∈ es) : e.1 ∈ budget ∧ e.2 ∈ budget := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have x : z.1 ∈ xs := mx ▸ List.mem_map_of_mem hz
    have y : z.2 ∈ ys := my ▸ List.mem_map_of_mem hz
    exact ⟨labels _ (xl _ x),
      labels _ (yl _ y)⟩
  have cap (r : Nat) : uses r es ≤ 2*r+1 := by
    let sel (i : Nat) := label i == r
    let chosen := (xs++ys).filter sel
    obtain ⟨s,range⟩ := interval r
    have sub : chosen ⊆ List.range' s (2*r+1) := by
      intro i hi
      obtain ⟨hm,eq⟩ := List.mem_filter.mp hi
      have hk : i < p.length := (List.mem_append.mp hm).elim (xl i) (yl i)
      exact List.mem_range'_1.mpr (range i hk (eq_of_beq eq))
    have bound := (nd.sublist List.filter_sublist).length_le_of_subset sub
    rw [List.length_range'] at bound
    have counts : uses r es = chosen.length := by
      change _ = ((xs++ys).filter sel).length
      rw [← List.countP_eq_length_filter,List.countP_append,← mx,← my]
      simp only [uses,es,List.countP_map]; rfl
    exact counts ▸ bound
  have estimate := layerBudget es.length es (budget) (by omega) ord dom cap
  simpa [es,ps,len,v.ly] using estimate

theorem staircase_upper {k w : Nat} (h : HasWeakTwins (staircase k) w) : w ≤ (List.range k).sum := by
  apply labelledUpper (layer k) (List.range k) _ _ _ h
  · simpa only [staircase_length] using stairOrder k
  · intro i hi
    exact List.mem_range.mpr (stairBounds _ _ (by simpa only [staircase_length] using hi)).1
  · simpa only [staircase_length] using layerInterval k

private theorem rangeSum (k : Nat) : 2*(List.range k).sum+k = k*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.range_succ,List.sum_append,List.sum_singleton,squareStep]; omega

theorem staircase_defect {k w : Nat} (h : HasWeakTwins (staircase k) w) :
    2*w+k ≤ (staircase k).length := by
  have hs := rangeSum k
  have := staircase_upper h
  rw [staircase_length]; omega



/-- Increase the length of the top layer to l while retaining k smaller layers. -/
def padded (k l : Nat) := List.range' (k*k) l ++ staircase k

theorem padded_perm (k l : Nat) : IsPerm (k*k+l) (padded k l) := by
  unfold IsPerm padded
  rw [List.range_add]
  simpa [← List.range'_eq_map_range] using
    ((staircase_perm k).append_left (List.range' (k*k) l)).trans List.perm_append_comm

theorem padded_upper {k l w : Nat} (wide : 2*k+1 ≤ l) (h : HasWeakTwins (padded k l) w) :
    2*w+k ≤ k*k+l := by
  let j := l/2
  let lab (i : Nat) := if i < l then j else layer k (i-l)
  let p := padded k l
  have len : p.length = l+k*k := by simp [p,padded]
  have front (i : Nat) (hi : i < l) : p.getD i 0 = k*k+i := by
    simp [p,padded,List.getD_eq_getElem?_getD,List.getElem?_append,hi]
  have tail (i : Nat) (hi : l ≤ i) : p.getD i 0 = (staircase k).getD (i-l) 0 := by
    simp [p,padded,List.getD_eq_getElem?_getD,List.getElem?_append,Nat.not_lt.mpr hi]
  have step (a b : Nat) (ab : a < b) (hb : b < p.length) : lab b ≤ lab a ∧
      (p.getD a 0 < p.getD b 0 ↔ lab a = lab b) := by
    by_cases btop : b < l
    · have atop : a < l := by omega
      rw [front a atop,front b btop]; simp [lab,atop,btop,ab]
    · rw [tail b (by omega)]
      have smaller := stairBounds k (b-l) (by omega)
      by_cases atop : a < l
      · rw [front a atop]; simp only [lab,atop,btop,↓reduceIte]
        dsimp [j]; omega
      · rw [tail a (by omega)]
        simpa only [lab,atop,btop,↓reduceIte] using stairOrder k (a-l) (b-l) (by omega) (by omega)
  have dom (i : Nat) (hi : i < p.length) : lab i ∈ j::List.range k := by
    by_cases top : i < l
    · simp [lab,top]
    · exact List.mem_cons_of_mem _ (List.mem_range.mpr (by
        simpa [lab,top] using (stairBounds k (i-l) (by omega)).1))
  have intervals (r : Nat) : ∃ s, ∀ i, i < p.length → lab i = r → s ≤ i ∧ i < s+(2*r+1) := by
    by_cases top : r = j
    · subst r; refine ⟨0,?_⟩
      intro i hi he
      by_cases pos : i < l
      · dsimp [j]; omega
      · have b := (stairBounds k (i-l) (by omega)).1
        simp only [lab,pos,↓reduceIte] at he
        dsimp [j] at he; omega
    · obtain ⟨s,hs⟩ := layerInterval k r
      refine ⟨l+s,?_⟩
      intro i hi he
      by_cases pos : i < l
      · simp [lab,pos] at he; omega
      · simp only [lab,pos,↓reduceIte] at he
        have := hs (i-l) (by omega) he
        omega
  have res := labelledUpper lab (j::List.range k) step dom intervals h
  simp only [List.sum_cons,j] at res
  have := rangeSum k
  omega


/-- Candidate increasing lists of a fixed size in a consecutive interval. -/
private def choices (s : Nat) : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _+1 => []
  | m+1, w+1 => ((choices (s+1) m w).map (s :: ·)) ++ choices (s+1) m (w+1)

private theorem choices_complete {xs : List Nat} (inc : IsStrictlyInc xs)
    (m s : Nat) (bounds : ∀ i ∈ xs, s ≤ i ∧ i < s+m) :
    xs ∈ choices s m xs.length := by
  induction m generalizing xs s with
  | zero =>
    cases xs with
    | nil => simp [choices]
    | cons i xs => have := bounds i (by simp); omega
  | succ m ih =>
    cases xs with
    | nil => simp [choices]
    | cons i xs =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp inc
      have bi := bounds i (by simp)
      simp only [List.length_cons, choices, List.mem_append, List.mem_map]
      by_cases h : s = i
      · subst i
        exact Or.inl ⟨xs, ih tail _ (by intro k hk; have := first k hk
                                        have := bounds k (by simp [hk]); omega), rfl⟩
      · apply Or.inr
        apply ih inc
        intro j hj
        have := bounds j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · have := first j hj; omega

private def testPair (p xs ys : List Nat) : Bool :=
  xs.all (fun i => !ys.contains i) && decide (shape (values p xs) = shape (values p ys))

private def test (p : List Nat) (w : Nat) :=
  let cs := choices 0 p.length w
  cs.any fun xs => cs.any fun ys => testPair p xs ys

private theorem test_complete {p w} (h : HasWeakTwins p w) : test p w = true := by
  obtain ⟨xs, ys, v⟩ := h
  have mem {l : List Nat} (hl : IsSubseq p l) (len : l.length = w) :
      l ∈ choices 0 p.length w := len ▸ choices_complete hl.1 p.length 0
        (by intro i hi; exact ⟨Nat.zero_le _, by simpa using hl.2 i hi⟩)
  have hx := mem v.left v.lx
  have hy := mem v.right v.ly
  apply List.any_eq_true.mpr
  refine ⟨xs,hx,List.any_eq_true.mpr ⟨ys,hy,?_⟩⟩
  simpa [testPair, PosDisjoint, SameUpDown] using And.intro v.apart v.signs

theorem wt_lower {n w : Nat} (hw : w ≤ n/2)
    (allPerm : ∀ p, IsPerm n p → HasWeakTwins p w) : w ≤ wt n := by
  classical
  unfold wt
  let l := (List.range (n/2+1)).filter (fun k => ∀ p, IsPerm n p → HasWeakTwins p k)
  have mem : w ∈ l := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true allPerm⟩
  change w ≤ l.max?.getD 0
  rw [List.max?_eq_some_max (List.ne_nil_of_mem mem)]
  exact List.le_max_of_mem mem

theorem wt_fifth (n : Nat) : n/5 ≤ wt n := by
  apply wt_lower (by omega)
  intro p hp
  have len := hp.length_eq
  rw [List.length_range] at len
  rw [← len]
  exact fifth_lower p (hp.nodup_iff.mpr List.nodup_range)

private theorem wt_le_cert {n b : Nat} {p : List Nat} (hp : IsPerm n p)
    (cert : ((List.range (n/2+1)).all fun w => decide (w ≤ b) || !test p w) = true) :
    wt n ≤ b := by
  classical
  unfold wt
  let l := (List.range (n/2+1)).filter (fun k => ∀ q, IsPerm n q → HasWeakTwins q k)
  change l.max?.getD 0 ≤ b
  generalize he : l.max? = opt
  cases opt with
  | none => simp
  | some a =>
    obtain ⟨ha,_⟩ := List.max?_eq_some_iff.mp he
    simp only [l, List.mem_filter, decide_eq_true_eq] at ha
    have := List.all_eq_true.mp cert a ha.1
    simp [test_complete (ha.2 p hp)] at this
    exact this

theorem wt_quarter (n : Nat) : n/4 ≤ wt n := by
  apply wt_lower (by omega)
  intro p hp
  have len := hp.length_eq
  rw [List.length_range] at len
  rw [← len]
  exact quarter_lower p (hp.nodup_iff.mpr List.nodup_range)

private theorem guaranteed (n : Nat) (p : List Nat) (hp : IsPerm n p) : HasWeakTwins p (wt n) := by
  classical
  unfold wt
  let l := (List.range (n/2+1)).filter (fun w => ∀ q, IsPerm n q → HasWeakTwins q w)
  change HasWeakTwins p (l.max?.getD 0)
  generalize he : l.max? = z
  cases z with
  | none =>
    obtain ⟨xs,ys,h,_⟩ := emptyReady p 0 (fun _ => True)
    exact ⟨xs,ys,h⟩
  | some w =>
    have mem := (List.max?_eq_some_iff.mp he).1
    simp only [l,List.mem_filter,decide_eq_true_eq] at mem
    exact mem.2 p hp

private theorem shapeTake (xs : List Nat) (k : Nat) :
    shape (xs.take k) = (shape xs).take (k-1) := by
  induction k generalizing xs with
  | zero => simp [shape]
  | succ k ih =>
    match xs,k with
    | [],_ | [_],_ | _::_::_,0 => simp [shape]
    | a::b::xs,k+1 =>
      simpa only [List.take_succ_cons,shape,Nat.add_one_sub_one,List.cons.injEq,true_and] using
        congrArg (List.cons (decide (a < b))) (ih (b::xs))

theorem twins_prefix {p w k} (h : HasWeakTwins p w) (hk : k ≤ w) : HasWeakTwins p k := by
  obtain ⟨xs,ys,v⟩ := h
  have L := List.take_sublist k xs
  have R := List.take_sublist k ys
  refine ⟨xs.take k,ys.take k,⟨⟨v.left.1.sublist L,fun i hi => v.left.2 i (L.subset hi)⟩,
    ⟨v.right.1.sublist R,fun i hi => v.right.2 i (R.subset hi)⟩,
    fun i hi hy => v.apart i (L.subset hi) (R.subset hy),by simp [v.lx,hk],by simp [v.ly,hk],?_⟩⟩
  have eq := v.signs
  unfold SameUpDown values at eq ⊢
  simpa only [List.map_take,shapeTake] using congrArg (List.take (k-1)) eq

theorem length_cap {p w} (h : HasWeakTwins p w) : 2*w ≤ p.length := by
  obtain ⟨xs,ys,v⟩ := h
  have nd : (xs++ys).Nodup := List.nodup_append.mpr
    ⟨v.left.1.imp Nat.ne_of_lt,v.right.1.imp Nat.ne_of_lt,fun i hi j hj eq => v.apart i hi (eq ▸ hj)⟩
  have sub : xs++ys ⊆ List.range p.length := fun i hi =>
    List.mem_range.mpr ((List.mem_append.mp hi).elim (v.left.2 i) (v.right.2 i))
  have := nd.length_le_of_subset sub
  simp only [List.length_append,List.length_range,v.lx,v.ly] at this
  omega

theorem wt_spec (n w : Nat) : w ≤ wt n ↔ ∀ p, IsPerm n p → HasWeakTwins p w := by
  constructor
  · exact fun h p hp => twins_prefix (guaranteed n p hp) h
  · intro h
    have cap := length_cap (h (List.range n) (List.Perm.refl _))
    simp only [List.length_range] at cap
    exact wt_lower (by omega) h


theorem wt_square_upper (k : Nat) : 2*wt (k*k)+k ≤ k*k := by
  simpa only [staircase_length] using staircase_defect (guaranteed _ _ (staircase_perm k))

theorem wt_sqrt_upper (n : Nat) : 2*wt n + (n.sqrt-1) ≤ n := by
  cases sq : n.sqrt with
  | zero =>
    have hz := Nat.lt_succ_sqrt n
    rw [sq] at hz
    have en : n = 0 := by omega
    subst n
    have h := wt_square_upper 0
    simpa using h
  | succ k =>
    let l := n-k*k
    have hs := Nat.sqrt_le n
    rw [sq,squareStep] at hs
    have sum : k*k+l = n := by dsimp [l]; omega
    have hp := padded_perm k l
    rw [sum] at hp
    have h := padded_upper (k := k) (l := l) (by dsimp [l]; omega) (guaranteed n _ hp)
    omega


private theorem smallWitness {p : List Nat} {w} {xs ys : List Nat}
    (hx : IsSubseq p xs) (hy : IsSubseq p ys) (hd : PosDisjoint xs ys)
    (lx : xs.length = w) (ly : ys.length = w) (h : SameUpDown p xs ys) :
    HasWeakTwins p w := ⟨xs,ys,⟨hx,hy,hd,lx,ly,h⟩⟩

local macro "use_pair" h:term : tactic => `(tactic|
  exact smallWitness (by simp [IsSubseq, IsStrictlyInc] <;> omega)
    (by simp [IsSubseq, IsStrictlyInc] <;> omega)
    (by simp [PosDisjoint]) rfl rfl $h)

private theorem length2 (p : List Nat) (hn : 2 ≤ p.length) : HasWeakTwins p 1 := by
  have h : SameUpDown p [0] [1] := rfl
  use_pair h

private theorem length5 (p : List Nat) (hn : 5 ≤ p.length) : HasWeakTwins p 2 := by
  by_cases h0 : SameUpDown p [0,1] [2,3]
  · use_pair h0
  by_cases h1 : SameUpDown p [0,1] [3,4]
  · use_pair h1
  by_cases h2 : SameUpDown p [1,4] [2,3]
  · use_pair h2
  by_cases h3 : SameUpDown p [0,2] [1,3]
  · use_pair h3
  simp only [SameUpDown, values, List.map_cons, List.map_nil, shape, List.cons.injEq,
    and_true, decide_eq_decide] at *
  omega

set_option maxHeartbeats 4000000 in
private theorem length8 (p : List Nat) (hn : 8 ≤ p.length) : HasWeakTwins p 3 := by
  by_cases h0 : SameUpDown p [0,1,2] [3,4,5]
  · use_pair h0
  by_cases h1 : SameUpDown p [0,1,2] [4,5,6]
  · use_pair h1
  by_cases h2 : SameUpDown p [1,2,6] [3,4,5]
  · use_pair h2
  by_cases h3 : SameUpDown p [0,3,4] [1,2,6]
  · use_pair h3
  by_cases h4 : SameUpDown p [0,1,5] [2,3,4]
  · use_pair h4
  by_cases h5 : SameUpDown p [0,3,4] [2,5,6]
  · use_pair h5
  by_cases h6 : SameUpDown p [1,5,7] [2,4,6]
  · use_pair h6
  by_cases h7 : SameUpDown p [1,4,7] [2,3,5]
  · use_pair h7
  by_cases h8 : SameUpDown p [0,2,3] [4,6,7]
  · use_pair h8
  by_cases h9 : SameUpDown p [0,2,6] [1,5,7]
  · use_pair h9
  by_cases h10 : SameUpDown p [0,1,2] [5,6,7]
  · use_pair h10
  simp only [SameUpDown, values, List.map_cons, List.map_nil, shape, List.cons.injEq,
    and_true, decide_eq_decide] at *
  grind (splits := 10000) only

private theorem zeroTwins (p : List Nat) : HasWeakTwins p 0 := by
  obtain ⟨xs,ys,h,_⟩ := emptyReady p 0 (fun _ => True)
  exact ⟨xs,ys,h⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem wt_1 : wt 1 = 0 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0])
    · exact (by decide : List.Perm [0] (List.range 1))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    exact zeroTwins p


theorem wt_2 : wt 2 = 1 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,1])
    · exact (by decide : List.Perm [0,1] (List.range 2))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length2
    have := hp.length_eq
    simp at this
    omega


theorem wt_3 : wt 3 = 1 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,1,2])
    · exact (by decide : List.Perm [0,1,2] (List.range 3))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length2
    have := hp.length_eq
    simp at this
    omega


theorem wt_4 : wt 4 = 1 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,3,2,1])
    · exact (by decide : List.Perm [0,3,2,1] (List.range 4))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length2
    have := hp.length_eq
    simp at this
    omega


theorem wt_5 : wt 5 = 2 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,1,2,3,4])
    · exact (by decide : List.Perm [0,1,2,3,4] (List.range 5))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length5
    have := hp.length_eq
    simp at this
    omega


theorem wt_6 : wt 6 = 2 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,1,2,5,4,3])
    · exact (by decide : List.Perm [0,1,2,5,4,3] (List.range 6))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length5
    have := hp.length_eq
    simp at this
    omega


theorem wt_7 : wt 7 = 2 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,5,4,3,2,1,6])
    · exact (by decide : List.Perm [0,5,4,3,2,1,6] (List.range 7))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length5
    have := hp.length_eq
    simp at this
    omega


theorem wt_8 : wt 8 = 3 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,1,2,3,4,7,6,5])
    · exact (by decide : List.Perm [0,1,2,3,4,7,6,5] (List.range 8))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length8
    have := hp.length_eq
    simp at this
    omega


theorem wt_9 : wt 9 = 3 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,1,2,7,6,5,4,3,8])
    · exact (by decide : List.Perm [0,1,2,7,6,5,4,3,8] (List.range 9))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length8
    have := hp.length_eq
    simp at this
    omega


theorem wt_10 : wt 10 = 3 := by
  apply Nat.le_antisymm
  · apply wt_le_cert (p := [0,5,4,3,2,1,7,8,9,6])
    · exact (by decide : List.Perm [0,5,4,3,2,1,7,8,9,6] (List.range 10))
    · decide +kernel
  · apply wt_lower (by decide)
    intro p hp
    apply length8
    have := hp.length_eq
    simp at this
    omega


end WeakTwins
