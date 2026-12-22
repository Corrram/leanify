import GapUnblockJB306.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB306.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB306 "article.tex" using GapUnblockJB306.Proofs
