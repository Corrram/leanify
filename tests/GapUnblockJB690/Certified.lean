import GapUnblockJB690.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB690.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB690 "article.tex" using GapUnblockJB690.Proofs
