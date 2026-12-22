import GapUnblockJB346.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB346.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB346 "article.tex" using GapUnblockJB346.Proofs
