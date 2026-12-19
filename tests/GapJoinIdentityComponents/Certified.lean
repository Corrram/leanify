import GapJoinIdentityComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapJoinIdentityComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapJoinIdentityComponents "article.tex" using GapJoinIdentityComponents.Proofs
