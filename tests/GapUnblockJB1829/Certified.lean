import GapUnblockJB1829.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1829.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1829 "article.tex" using GapUnblockJB1829.Proofs
