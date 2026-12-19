import GapUnblockJB878.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB878.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB878 "article.tex" using GapUnblockJB878.Proofs
