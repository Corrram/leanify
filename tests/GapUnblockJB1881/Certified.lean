import GapUnblockJB1881.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1881.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1881 "article.tex" using GapUnblockJB1881.Proofs
