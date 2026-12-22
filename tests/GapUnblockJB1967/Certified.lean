import GapUnblockJB1967.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1967.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1967 "article.tex" using GapUnblockJB1967.Proofs
