import GapUnblockJB427.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB427.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB427 "article.tex" using GapUnblockJB427.Proofs
