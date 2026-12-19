import GapUnblockJB458.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB458.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB458 "article.tex" using GapUnblockJB458.Proofs
