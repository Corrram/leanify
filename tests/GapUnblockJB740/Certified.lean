import GapUnblockJB740.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB740.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB740 "article.tex" using GapUnblockJB740.Proofs
