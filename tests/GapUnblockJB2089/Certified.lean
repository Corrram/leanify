import GapUnblockJB2089.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2089.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2089 "article.tex" using GapUnblockJB2089.Proofs
