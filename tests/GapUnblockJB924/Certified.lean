import GapUnblockJB924.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB924.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB924 "article.tex" using GapUnblockJB924.Proofs
