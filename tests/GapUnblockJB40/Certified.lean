import GapUnblockJB40.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB40.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB40 "article.tex" using GapUnblockJB40.Proofs
