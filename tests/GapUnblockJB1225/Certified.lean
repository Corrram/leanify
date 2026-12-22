import GapUnblockJB1225.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1225.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1225 "article.tex" using GapUnblockJB1225.Proofs
