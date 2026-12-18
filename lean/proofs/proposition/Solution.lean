import Target

def tfEval (smaller larger : ℕ) (friendly : Bool) (depth : ℕ) : ℕ → ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
      (fun _ previous remaining =>
        [smaller, larger].foldl (fun (best : ℕ × ℕ) removed =>
          if 0 < removed ∧ removed ≤ remaining then
            let continuation := previous (remaining - removed)
            let candidate := (removed + continuation.2, continuation.1)
            if best.1 < candidate.1 ∨
                (best.1 = candidate.1 ∧
                  ((friendly = true ∧ best.2 < candidate.2) ∨
                    (friendly = false ∧ candidate.2 < best.2))) then
              candidate
            else
              best
          else
            best) (0, 0))
      depth

def tfV (a b : ℕ) (f : Bool) (n : ℕ) := tfEval a b f n n
def tfPick (f : Bool) (p q : ℕ × ℕ) :=
  if p.1 < q.1 ∨ (p.1 = q.1 ∧ ((f = true ∧ p.2 < q.2) ∨
    (f = false ∧ q.2 < p.2))) then q else p

def tfMove (d : ℕ) (p : ℕ × ℕ) := (d+p.2,p.1)

variable {a b : ℕ}
lemma tfStep (ha : 0 < a) (hab : a < b) (f : Bool) (d n : ℕ) :
    tfEval a b f (d+1) n =
      if n < a then (0,0) else if n < b then tfMove a (tfEval a b f d (n-a)) else
      tfPick f (tfMove a (tfEval a b f d (n-a))) (tfMove b (tfEval a b f d (n-b))) := by
  have hb : 0 < b := by omega
  have hp : 0 < a + (tfEval a b f d (n-a)).2 := by omega
  by_cases h : n < a
  · simp [tfEval,List.foldl,ha,hb,h,Nat.not_le.mpr h,Nat.not_le.mpr (show n < b by omega)]
  unfold tfEval at hp
  by_cases j : n < b
  · simp [tfEval,List.foldl,ha,hb,h,j,Nat.le_of_not_lt h,Nat.not_le.mpr j,hp,tfMove]
  simp [tfEval,List.foldl,ha,hb,h,j,Nat.le_of_not_lt h,Nat.le_of_not_lt j,hp,tfMove,tfPick]

lemma tfDepth (ha : 0 < a) (hab : a < b) (f : Bool) (n d : ℕ) (hd : n ≤ d) :
    tfEval a b f d n = tfV a b f n := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    unfold tfV
    cases n with
    | zero =>
      cases d with
      | zero => rfl
      | succ d => rw [tfStep ha hab,ite_eq_left ha]; rfl
    | succ n =>
      cases d with
      | zero => omega
      | succ d =>
        rw [tfStep ha hab,tfStep ha hab f n (n+1)]
        rw [ih (n+1-a) (by omega) d (by omega),ih (n+1-b) (by omega) d (by omega),
          ih (n+1-a) (by omega) n (by omega),ih (n+1-b) (by omega) n (by omega)]

lemma tfRec (ha : 0 < a) (hab : a < b) (f : Bool) (n : ℕ) :
    tfV a b f n =
      if n < a then (0,0) else if n < b then tfMove a (tfV a b f (n-a)) else
      tfPick f (tfMove a (tfV a b f (n-a))) (tfMove b (tfV a b f (n-b))) := by
  rw [← tfDepth ha hab f n (n+1) (by omega), tfStep ha hab,
    tfDepth ha hab f (n-a) n (by omega),tfDepth ha hab f (n-b) n (by omega)]

def tfStair (a d : ℕ) : ℕ → ℕ → ℕ
  | 0,x => if a ≤ x then a else 0
  | q+1,x => if a ≤ x then a else tfStair a d q (x+d) - d

lemma tfBounds (a d q x : ℕ) :
    tfStair a d q x ≤ x ∧ tfStair a d q x ≤ a ∧ (a ≤ x → tfStair a d q x = a) := by
  induction q generalizing x with
  | zero => rw [tfStair]; split <;> omega
  | succ q ih =>
    have := ih (x+d)
    rw [tfStair]
    split <;> omega

def tfLo (a b q : ℕ) (f : Bool) :=
  ∀ x < b, tfV a b f (2*(q*b)+x) = (q*b+tfStair a (b-a) q x,q*b)

def tfHi (a b q : ℕ) (f : Bool) :=
  ∀ x < b, tfV a b f (2*(q*b)+b+x) = (q*b+b,q*b+tfStair a (b-a) q x)

lemma tfLoZero (ha : 0 < a) (hab : a < b) (hd : b ≤ 2*a) (f : Bool) :
    tfLo a b 0 f := by
  intro x hx
  simp only [zero_mul, mul_zero,zero_add,tfStair]
  rw [tfRec ha hab,ite_eq_left hx]
  by_cases h : x < a
  · simp [h,Nat.not_le.mpr h]
  rw [ite_eq_right h,ite_eq_left (by omega),tfRec ha hab,ite_eq_left (by omega)]
  rfl


lemma tfNext (a d q x : ℕ) : tfStair a d (q+1) x =
    if a ≤ x then a else tfStair a d q (x+d) - d := by rw [tfStair]

lemma tfRise (a d q x : ℕ) : tfStair a d q x ≤ tfStair a d (q+1) x := by
  induction q generalizing x with
  | zero =>
    rw [tfStair,tfStair]
    split <;> omega
  | succ q ih =>
    have h := ih (x+d)
    rw [tfNext a d q x,tfNext a d (q+1) x]
    split <;> omega

lemma tfCompare (a b c u v : ℕ) (f : Bool) (ha : a < b) (he : u ≤ v-(b-a)) :
    tfPick f (a+(c+v),c+b) (b+(c+u),c+b) = (c+b+(v-(b-a)),c+b) := by
  unfold tfPick
  simp only [lt_self_iff_false,and_false,or_self,or_false]
  split
  · apply Prod.ext
    · dsimp; omega
    · rfl
  · apply Prod.ext
    · dsimp; omega
    · rfl

lemma tfLowPart (ha : 0 < a) (hab : a < b) {q : ℕ} {f : Bool}
    (hi : tfHi a b q f) (x : ℕ) (hx : x < a) :
    tfV a b f (2*((q+1)*b)+x) =
      ((q+1)*b+tfStair a (b-a) (q+1) x,(q+1)*b) := by
  have he := tfRise a (b-a) q x
  rw [Nat.succ_mul q b,tfRec ha hab,ite_eq_right (by omega),ite_eq_right (by omega),
    show 2*(q*b+b)+x-b = 2*(q*b)+b+x by omega,hi x (by omega),
    show 2*(q*b+b)+x-a = 2*(q*b)+b+(x+(b-a)) by omega,hi _ (by omega)]
  rw [tfNext a (b-a) q x,ite_eq_right (by omega)] at he ⊢
  exact tfCompare a b (q*b) _ _ f hab he

lemma tfLowTie (ha : 0 < a) (hab : a < b) (hd : b ≤ 2*a) {q : ℕ} {f : Bool}
    (hi : tfHi a b q f) (x : ℕ) (hx : x < b) (hx' : a ≤ x) :
    tfV a b f (2*((q+1)*b)+x) =
      ((q+1)*b+a,(q+1)*b + if f then tfStair a (b-a) (q+1) (x-a) else 0) := by
  have hb : b ≤ (q+1)*b := by rw [Nat.succ_mul q b]; omega
  rw [tfRec ha hab,ite_eq_right (by omega),ite_eq_right (by omega),
    show 2*((q+1)*b)+x-b = 2*(q*b)+b+x by rw [Nat.succ_mul q b]; omega,hi x hx,
    show 2*((q+1)*b)+x-a = 2*((q+1)*b)+(x-a) by omega,
    tfLowPart ha hab hi _ (by omega),(tfBounds a (b-a) q x).2.2 hx']
  unfold tfPick tfMove
  rw [Nat.succ_mul q b]
  dsimp only
  have e : a + (q*b+b) = b+(q*b+a) := by omega
  rw [e]
  cases f
  · by_cases hz : tfStair a (b-a) (q+1) (x-a) = 0
    · simp [hz, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have hh : q*b+b < q*b+b+tfStair a (b-a) (q+1) (x-a) := by omega
    rw [ite_eq_left (Or.inr ⟨rfl,Or.inr ⟨rfl,hh⟩⟩)]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma tfUpper (ha : 0 < a) (hab : a < b) {q : ℕ} {f : Bool}
    (lo : tfLo a b q f) : tfHi a b q f := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    rw [tfRec ha hab,ite_eq_right (by omega),ite_eq_right (by omega),
      show 2*(q*b)+b+x-b = 2*(q*b)+x by omega,lo x hx]
    by_cases h : x < a
    · rw [show 2*(q*b)+b+x-a = 2*(q*b)+(x+(b-a)) by omega,lo _ (by omega)]
      unfold tfPick tfMove
      rw [ite_eq_left (Or.inl (show a+q*b < b+q*b by omega)), Nat.add_comm b (q*b)]
    · rw [show 2*(q*b)+b+x-a = 2*(q*b)+b+(x-a) by omega,ih _ (by omega) (by omega)]
      have hh := (tfBounds a (b-a) q (x-a)).1
      unfold tfPick tfMove
      rw [ite_eq_left (Or.inl (show a+(q*b+tfStair a (b-a) q (x-a)) < b+q*b by omega)),
        Nat.add_comm b (q*b)]


lemma tfDiv {d : ℕ} (h : d ∣ a) (q x : ℕ) : d ∣ tfStair a d q x := by
  induction q generalizing x with
  | zero => rw [tfStair]; split <;> simp [h]
  | succ q ih =>
    rw [tfStair]
    split
    · exact h
    · exact Nat.dvd_sub (ih _) (dvd_refl _)

lemma teBlocks (ha : 0 < a) (hab : a < b) (hd : b ≤ 2*a) (dv : b-a ∣ a)
    (f : Bool) (q : ℕ) : tfLo a b q f ∧ tfHi a b q f := by
  induction q with
  | zero =>
    have h := tfLoZero ha hab hd f
    exact ⟨h,tfUpper ha hab h⟩
  | succ q ih =>
    have h : tfLo a b (q+1) f := by
      intro x hx
      by_cases e : x < a
      · exact tfLowPart ha hab ih.2 x e
      have z : tfStair a (b-a) (q+1) (x-a) = 0 := by
        have := (tfBounds a (b-a) (q+1) (x-a)).1
        by_contra hn
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (tfDiv dv (q+1) (x-a))
        omega
      rw [tfLowTie ha hab hd ih.2 x hx (by omega),
        (tfBounds a (b-a) (q+1) x).2.2 (by omega),z]
      simp
    exact ⟨h,tfUpper ha hab h⟩

def teTab (lowerMove upperMove : Nat) (friendly : Bool) (n : Nat) :=
  Nat.rec (motive := fun _ => Array (Nat × Nat)) Array.empty
          (fun currentHeap earlier =>
            let candidate (move : Nat) : Nat × Nat :=
              let previous := (earlier[currentHeap - move]?).getD (0, 0)
              (move + previous.2, previous.1)
            let payoff :=
              if currentHeap < lowerMove then (0, 0)
              else if currentHeap < upperMove then candidate lowerMove
              else
                let lower := candidate lowerMove
                let upper := candidate upperMove
                if upper.1 < lower.1 then lower
                else if lower.1 < upper.1 then upper
                else
                  (lower.1, if friendly then max lower.2 upper.2 else min lower.2 upper.2)
            earlier.push payoff)
          n

def teOut (a b : ℕ) (f : Bool) (n : ℕ) := ((teTab a b f (n+1))[n]?).getD (0,0)

lemma teLookup (f : Bool) (n : ℕ) :
    (teTab a b f n).size = n ∧
    ∀ i < n, ((teTab a b f n)[i]?).getD (0,0) = teOut a b f i := by
  induction n with
  | zero => exact ⟨rfl,fun i hi => by omega⟩
  | succ n ih =>
    constructor
    · simp only [teTab,Array.size_push] at *
      exact congrArg Nat.succ ih.1
    intro i hi
    by_cases eq : i = n
    · subst i; rfl
    have lt : i < (teTab a b f n).size := by rw [ih.1]; omega
    refine Eq.trans ?_ (ih.2 i (by omega))
    have sz := ih.1
    unfold teTab at sz ⊢
    simp only [Array.getElem?_push,sz,eq,Ne.symm eq,↓reduceIte]

lemma tePick (f : Bool) (p q : ℕ × ℕ) :
    (if q.1 < p.1 then p else if p.1 < q.1 then q else
      (p.1, if f then max p.2 q.2 else min p.2 q.2)) = tfPick f p q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨u,v⟩ := q
  cases f <;> simp [tfPick] <;> split_ifs <;> simp <;> omega

lemma teAgree (ha : 0 < a) (hab : a < b) (f : Bool) (n : ℕ) :
    teOut a b f n = tfV a b f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := teLookup (a:=a) (b:=b) f n
    have get : ∀ i < n, ((teTab a b f n)[i]?).getD (0,0) = tfV a b f i :=
      fun i hi => (h.2 i hi).trans (ih i hi)
    rw [tfRec ha hab]
    unfold teOut
    have sz := h.1
    unfold teTab at get sz ⊢
    simp only [Array.getElem?_push,sz,lt_self_iff_false,↓reduceIte,Option.getD_some]
    by_cases l : n < a
    · simp [l]
    rw [get (n-a) (by omega)]
    by_cases u : n < b
    · simp [l,u,tfMove]
    rw [get (n-b) (by omega)]
    simp only [l,u,↓reduceIte]
    exact tePick f (tfMove a (tfV a b f (n-a))) (tfMove b (tfV a b f (n-b)))

theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hab hk
  obtain ⟨k,hk,h⟩ := hk
  rw [Nat.mul_succ] at h
  have e : a = (b-a)*k := by rw [Nat.sub_mul]; omega
  have dv : b-a ∣ a := ⟨k,e⟩
  have hd : b ≤ 2*a := by have := Nat.le_of_dvd ha dv; omega
  intro outcome n
  change teOut a b true n = teOut a b false n
  rw [teAgree ha hab,teAgree ha hab]
  let q := n / (2*b)
  let x := n % (2*b)
  have hx : x < 2*b := Nat.mod_lt _ (by omega)
  have hn : n = 2*(q*b)+x := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc, Nat.mul_comm q (2*b),
      Nat.add_comm]
    exact (Nat.mod_add_div n (2*b)).symm
  rw [hn]
  by_cases h' : x < b
  · rw [(teBlocks ha hab hd dv true q).1 x h',(teBlocks ha hab hd dv false q).1 x h']
  rw [show 2*(q*b)+x = 2*(q*b)+b+(x-b) by omega,
    (teBlocks ha hab hd dv true q).2 _ (by omega),(teBlocks ha hab hd dv false q).2 _ (by omega)]
