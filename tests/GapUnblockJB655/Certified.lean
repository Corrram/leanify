import GapUnblockJB655.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB655.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB655 "article.tex" using GapUnblockJB655.Proofs
