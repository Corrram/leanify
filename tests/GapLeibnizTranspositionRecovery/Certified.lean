import GapLeibnizTranspositionRecovery.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeibnizTranspositionRecovery.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeibnizTranspositionRecovery "article.tex" using GapLeibnizTranspositionRecovery.Proofs
