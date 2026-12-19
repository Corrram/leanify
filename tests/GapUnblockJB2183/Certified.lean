import GapUnblockJB2183.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB2183.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB2183 "article.tex" using GapUnblockJB2183.Proofs
