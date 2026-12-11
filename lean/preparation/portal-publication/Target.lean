import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (lowerMove upperMove : Nat), 0 < lowerMove → lowerMove < upperMove →
    (∃ k : Nat, 0 < k ∧ upperMove * k = lowerMove * (k + 1)) →
    let outcome (friendly : Bool) (heap : Nat) : Nat × Nat :=
      let table :=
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
          (heap + 1)
      (table[heap]?).getD (0, 0)
    ∀ heap : Nat, outcome true heap = outcome false heap
