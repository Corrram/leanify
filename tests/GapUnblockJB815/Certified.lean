import GapUnblockJB815.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB815.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB815 "article.tex" using GapUnblockJB815.Proofs
