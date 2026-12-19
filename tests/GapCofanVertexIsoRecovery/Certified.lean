import GapCofanVertexIsoRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCofanVertexIsoRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCofanVertexIsoRecovery "article.tex" using GapCofanVertexIsoRecovery.Proofs
