import Mathlib

open scoped BigOperators

def pahujaInsertRow : Nat → List Nat → List Nat × Option Nat
  | x, [] => ([x], none)
  | x, y :: ys =>
      if x < y then (x :: ys, some y)
      else
        let z := pahujaInsertRow x ys
        (y :: z.1, z.2)

def pahujaRowInsert : Nat → List (List Nat) → List (List Nat)
  | x, [] => [[x]]
  | x, r :: rs =>
      let z := pahujaInsertRow x r
      match z.2 with
      | none => z.1 :: rs
      | some y => z.1 :: pahujaRowInsert y rs

def pahujaInsertionTableau (w : List Nat) : List (List Nat) :=
  w.foldl (fun T x => pahujaRowInsert x T) []

def pahujaReadingWord {n : Nat} (M : Fin n → Fin n → Nat) : List Nat :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange n).flatMap (fun j =>
      List.replicate (M i j) j.val))

def pahujaShape {n : Nat} (M : Fin n → Fin n → Nat) : List Nat :=
  (pahujaInsertionTableau (pahujaReadingWord M)).map List.length

def pahujaInversions {n : Nat} (M : Fin n → Fin n → Nat) : Nat :=
  ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
    if i < k ∧ l < j then M i j * M k l else 0

def PahujaIsMinimal {n : Nat} (lam : List Nat) (M : Fin n → Fin n → Nat) : Prop :=
  pahujaShape M = lam ∧ ∀ M' : Fin n → Fin n → Nat, pahujaShape M' = lam → pahujaInversions M ≤ pahujaInversions M'

def PahujaIsPartitionN (n : Nat) (lam : List Nat) : Prop :=
  lam.length = n ∧ (∀ x ∈ lam, 0 < x) ∧ lam.Pairwise (· ≥ ·)

def wishpool_target_prop : Prop := ∀ (n : Nat) (lam : List Nat) (M : Fin n → Fin n → Nat),
  PahujaIsPartitionN n lam → PahujaIsMinimal lam M →
    (∀ i j, M i j = M j i) ∧
      ∃ s : Nat → Int, ∀ i j, (M i j : Int) = s (i.val + j.val)
