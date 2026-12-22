import GapUnblockJB1631.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1631.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1631 "article.tex" using GapUnblockJB1631.Proofs
