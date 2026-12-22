import GapUnblockJB1014.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1014.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1014 "article.tex" using GapUnblockJB1014.Proofs
