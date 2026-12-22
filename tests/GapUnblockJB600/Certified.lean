import GapUnblockJB600.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB600.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB600 "article.tex" using GapUnblockJB600.Proofs
