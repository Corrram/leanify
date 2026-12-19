import GapUnblockJB1649.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1649.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1649 "article.tex" using GapUnblockJB1649.Proofs
