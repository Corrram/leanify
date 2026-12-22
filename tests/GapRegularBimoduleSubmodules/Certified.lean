import GapRegularBimoduleSubmodules.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRegularBimoduleSubmodules.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRegularBimoduleSubmodules "article.tex" using GapRegularBimoduleSubmodules.Proofs
