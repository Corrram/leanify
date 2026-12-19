import GapUnblockJB999.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB999.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB999 "article.tex" using GapUnblockJB999.Proofs
