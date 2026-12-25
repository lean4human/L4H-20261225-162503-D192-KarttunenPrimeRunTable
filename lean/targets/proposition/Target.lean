import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Function.Iterate

def karttunenStep (x : ℕ) : Prop :=
  3 ∣ x ^ 2 + x + 1 ∧ Nat.Prime ((x ^ 2 + x + 1) / 3)

def karttunenValue (n j : ℕ) : ℕ :=
  (fun x : ℕ => (x ^ 2 + x + 1) / 3)^[j] n

def karttunenRun (n k : ℕ) : Prop :=
  (∀ j : ℕ, j < k → karttunenStep (karttunenValue n j)) ∧
  ¬ karttunenStep (karttunenValue n k)

def karttunenEntries : List ℕ :=
  [0,0,0,0,4,0,0,3,0,0,1,0,0,1,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,1,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,1,0,0,1,0,0,0,0,0,1,0,0,2,0,0,0,0,0,1,0,0,0,0,0,3,0,0,0,0,0,1,0,0]

def wishpool_target_prop : Prop :=
  karttunenEntries.length = 106 ∧
  ∀ i : Fin karttunenEntries.length, karttunenRun i.val (karttunenEntries.get i)
