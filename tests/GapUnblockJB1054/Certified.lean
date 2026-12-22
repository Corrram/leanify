import GapUnblockJB1054.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1054.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1054 "article.tex" using GapUnblockJB1054.Proofs
