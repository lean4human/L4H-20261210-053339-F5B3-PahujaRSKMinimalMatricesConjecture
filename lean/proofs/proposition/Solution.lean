-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.Permutation.RSKMinimalInversionHankelRefutation

open D5.S3.Combinatorics.Permutation

private theorem pahujaInsertRow_eq (x : Nat) (row : List Nat) :
    pahujaInsertRow x row = RSKMinimalInversionHankelRefutation.insertRow x row := by
  induction row with
  | nil =>
      simp only [pahujaInsertRow, RSKMinimalInversionHankelRefutation.insertRow]
  | cons y ys ih =>
      simp only [pahujaInsertRow, RSKMinimalInversionHankelRefutation.insertRow, ih]

private theorem pahujaRowInsert_eq (x : Nat) (tableau : List (List Nat)) :
    pahujaRowInsert x tableau = RSKMinimalInversionHankelRefutation.rowInsert x tableau := by
  induction tableau generalizing x with
  | nil =>
      simp only [pahujaRowInsert, RSKMinimalInversionHankelRefutation.rowInsert]
  | cons row rows ih =>
      cases bumped : (RSKMinimalInversionHankelRefutation.insertRow x row).2 <;>
        simp only [pahujaRowInsert, RSKMinimalInversionHankelRefutation.rowInsert,
          pahujaInsertRow_eq, bumped, ih]

private theorem pahujaShape_eq {n : Nat} (M : Fin n → Fin n → Nat) :
    pahujaShape M = RSKMinimalInversionHankelRefutation.shape M := by
  simp only [pahujaShape, RSKMinimalInversionHankelRefutation.shape, pahujaInsertionTableau,
    RSKMinimalInversionHankelRefutation.insertionTableau, pahujaReadingWord,
    RSKMinimalInversionHankelRefutation.readingWord, pahujaRowInsert_eq]

private theorem pahujaTarget_iff :
    wishpool_target_prop ↔ RSKMinimalInversionHankelRefutation.claim := by
  simp only [wishpool_target_prop, RSKMinimalInversionHankelRefutation.claim,
    PahujaIsPartitionN, RSKMinimalInversionHankelRefutation.IsPartitionN,
    PahujaIsMinimal, RSKMinimalInversionHankelRefutation.IsMinimal, pahujaShape_eq,
    pahujaInversions, RSKMinimalInversionHankelRefutation.inv]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact RSKMinimalInversionHankelRefutation.result (pahujaTarget_iff.mp h)
