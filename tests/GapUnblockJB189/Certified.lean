import GapUnblockJB189.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB189.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB189 "article.tex" using GapUnblockJB189.Proofs
