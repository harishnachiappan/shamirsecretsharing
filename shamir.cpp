// solver.cpp
#include <bits/stdc++.h>
using namespace std;

using i128 = __int128_t;
using ll = long long;

// Several distinct primes for modular arithmetic and CRT
static const vector<ll> PRIMES = {
    1000000007LL, 1000000009LL, 998244353LL, 1000000033LL, 1000000087LL, 1000000093LL
};

// --- modular helpers ---
ll modmul(ll a, ll b, ll mod) {
    return (ll)(((__int128)a * b) % mod);
}
ll modpow(ll a, ll e, ll mod) {
    ll res = 1 % mod;
    a %= mod;
    while (e) {
        if (e & 1) res = modmul(res, a, mod);
        a = modmul(a, a, mod);
        e >>= 1;
    }
    return res;
}
ll modinv(ll a, ll p) {
    a %= p; if (a < 0) a += p;
    return modpow(a, p - 2, p);
}

// convert a single digit char to int value (0..35)
int digitVal(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'z') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'Z') return 10 + (c - 'A');
    return 0;
}

// parse a number-string s in base 'base' and compute it modulo mod
ll parseValueMod(const string &s, int base, ll mod) {
    ll acc = 0;
    for (char ch : s) {
        if (ch == '_' || ch == ' ' || ch == '\'') continue;
        int dv = digitVal(ch);
        if (dv >= base) {
            // tolerate unexpected digits by reducing modulo base
            dv %= base;
        }
        acc = (modmul(acc, base, mod) + dv) % mod;
    }
    return acc;
}

// Convert string in base to unsigned big integer stored as decimal string.
// We use this only when we need to print or to convert full value if required.
// Not used in modular calculations here (we operate modularly).
string parseValueToDecimalString(const string &s, int base) {
    // use vector<int> digits in base 10^9 to do big-int multiply-add
    const uint32_t BASE = 1000000000u;
    vector<uint32_t> big; // little-endian limbs
    for (char ch : s) {
        if (ch == '_' || ch == ' ' || ch == '\'') continue;
        int dv = digitVal(ch);
        if (dv >= base) dv %= base;
        // multiply big by base, then add dv
        uint64_t carry = dv;
        for (size_t i = 0; i < big.size(); ++i) {
            uint64_t prod = (uint64_t)big[i] * (uint64_t)base + carry;
            big[i] = (uint32_t)(prod % BASE);
            carry = prod / BASE;
        }
        while (carry) {
            big.push_back((uint32_t)(carry % BASE));
            carry /= BASE;
        }
        if (big.empty() && dv != 0) big.push_back(dv);
    }
    if (big.empty()) return "0";
    // convert limbs to string
    string out;
    for (int i = (int)big.size() - 1; i >= 0; --i) {
        string part = to_string(big[i]);
        if (i != (int)big.size() - 1) {
            // pad to 9 digits
            out += string(9 - part.length(), '0') + part;
        } else out += part;
    }
    return out;
}

// Data structure for parsed share
struct ShareRaw { string keyname; int x; int base; string value; };

// Naive parser for the restricted JSON format used in assignment
// It looks for numeric keys (like "1", "2", "6") and extracts "base" and "value".
vector<ShareRaw> parseInputAll(istream &in) {
    string s((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
    vector<ShareRaw> res;
    size_t pos = 0;
    while (true) {
        size_t q = s.find('"', pos);
        if (q == string::npos) break;
        size_t q2 = s.find('"', q + 1);
        if (q2 == string::npos) break;
        string key = s.substr(q + 1, q2 - q - 1);
        pos = q2 + 1;
        bool isnumeric = !key.empty() && all_of(key.begin(), key.end(), [](char c){ return isdigit((unsigned char)c); });
        if (!isnumeric) continue;
        // find "base" after pos
        size_t basePos = s.find("\"base\"", pos);
        if (basePos == string::npos) continue;
        size_t colon = s.find(':', basePos);
        if (colon == string::npos) continue;
        size_t bq1 = s.find('"', colon);
        if (bq1 == string::npos) continue;
        size_t bq2 = s.find('"', bq1 + 1);
        if (bq2 == string::npos) continue;
        string baseStr = s.substr(bq1 + 1, bq2 - bq1 - 1);
        // find "value"
        size_t valPos = s.find("\"value\"", bq2);
        if (valPos == string::npos) continue;
        size_t colon2 = s.find(':', valPos);
        if (colon2 == string::npos) continue;
        size_t vq1 = s.find('"', colon2);
        if (vq1 == string::npos) continue;
        size_t vq2 = s.find('"', vq1 + 1);
        if (vq2 == string::npos) continue;
        string valStr = s.substr(vq1 + 1, vq2 - vq1 - 1);
        ShareRaw sh;
        sh.keyname = key;
        try { sh.x = stoi(key); } catch(...) { sh.x = 0; }
        int b = 10;
        try { b = stoi(baseStr); } catch(...) { b = 10; }
        sh.base = b;
        sh.value = valStr;
        res.push_back(sh);
        pos = vq2 + 1;
    }
    return res;
}

// Evaluate Lagrange interpolation at t using arrays xs, ys modulo mod
ll lagrange_eval_at_mod(const vector<ll> &xs, const vector<ll> &ys, ll t, ll mod) {
    int k = (int)xs.size();
    if (k == 0) return 0;
    ll result = 0;
    for (int i = 0; i < k; ++i) {
        ll num = 1;
        ll den = 1;
        for (int j = 0; j < k; ++j) {
            if (i == j) continue;
            ll a = (t - xs[j]) % mod; if (a < 0) a += mod;
            ll b = (xs[i] - xs[j]) % mod; if (b < 0) b += mod;
            num = modmul(num, a, mod);
            den = modmul(den, b, mod);
        }
        ll invden = modinv(den, mod);
        ll term = modmul(ys[i], modmul(num, invden, mod), mod);
        result += term;
        if (result >= mod) result -= mod;
    }
    return result % mod;
}

// Garner's algorithm to combine residues R mod P into an integer (i128)
i128 garner(const vector<ll> &P, const vector<ll> &R) {
    int m = (int)P.size();
    vector<i128> coeff(m), constants(m);
    for (int i = 0; i < m; ++i) { coeff[i] = 1; constants[i] = 0; }
    for (int k = 0; k < m; ++k) {
        ll pk = P[k];
        ll rhs = (ll)((R[k] - (ll)(constants[k] % pk) + pk) % pk);
        ll cmod = (ll)(coeff[k] % pk); if (cmod < 0) cmod += pk;
        ll invc = modinv(cmod, pk);
        ll t = modmul(rhs, invc, pk);
        for (int j = k + 1; j < m; ++j) {
            constants[j] += coeff[j] * (i128)t;
            coeff[j] *= (i128)pk;
        }
    }
    return constants[m-1];
}

string i128_to_string(i128 x) {
    if (x == 0) return "0";
    bool neg = false;
    if (x < 0) { neg = true; x = -x; }
    string s;
    while (x > 0) {
        int d = (int)(x % 10);
        s.push_back(char('0' + d));
        x /= 10;
    }
    if (neg) s.push_back('-');
    reverse(s.begin(), s.end());
    return s;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    // Read stdin (or ip.txt fallback)
    string inputAll;
    {
        // try stdin first
        std::ostringstream oss;
        oss << cin.rdbuf();
        inputAll = oss.str();
        if (inputAll.empty()) {
            // try file ip.txt in current folder
            ifstream f("ip.txt");
            if (f.is_open()) {
                ostringstream oss2;
                oss2 << f.rdbuf();
                inputAll = oss2.str();
                f.close();
            }
        }
    }
    if (inputAll.empty()) {
        cerr << "No input provided (stdin empty and ip.txt not found).\n";
        return 1;
    }

    // parse shares
    istringstream iss(inputAll);
    vector<ShareRaw> shares = parseInputAll(iss);
    if (shares.empty()) {
        cerr << "No shares parsed. Ensure input JSON is provided in expected format.\n";
        return 1;
    }

    // parse k from inputAll if present
    int K = -1;
    {
        size_t posk = inputAll.find("\"k\"");
        if (posk != string::npos) {
            size_t colon = inputAll.find(':', posk);
            if (colon != string::npos) {
                size_t p = colon + 1;
                while (p < inputAll.size() && isspace((unsigned char)inputAll[p])) p++;
                string num;
                while (p < inputAll.size() && isdigit((unsigned char)inputAll[p])) { num.push_back(inputAll[p]); p++; }
                if (!num.empty()) K = stoi(num);
            }
        }
    }
    if (K == -1) K = (int)shares.size();
    int n = (int)shares.size();
    int k = K;
    if (k > n) k = n;

    // xs and modular residues
    vector<ll> xs(n);
    for (int i = 0; i < n; ++i) xs[i] = shares[i].x;

    int Pn = (int)PRIMES.size();
    vector<vector<ll>> ys_mod(Pn, vector<ll>(n));
    for (int pi = 0; pi < Pn; ++pi) {
        ll mod = PRIMES[pi];
        for (int i = 0; i < n; ++i) ys_mod[pi][i] = parseValueMod(shares[i].value, shares[i].base, mod);
    }

    // If n small, do exact search; otherwise randomized sampling
    vector<int> bestSubset;
    vector<ll> bestSecretResidues(Pn, 0);
    int bestMatchCount = -1;

    if (n <= 20) {
        // try all combinations of size k exactly
        vector<int> idx(n);
        iota(idx.begin(), idx.end(), 0);
        vector<int> comb;
        function<void(int,int)> rec = [&](int start, int left) {
            if (left == 0) {
                // evaluate this comb
                vector<ll> sec(Pn);
                for (int pi = 0; pi < Pn; ++pi) {
                    vector<ll> sxs, sys;
                    sxs.reserve(k); sys.reserve(k);
                    for (int j = 0; j < (int)comb.size(); ++j) {
                        sxs.push_back(xs[comb[j]]);
                        sys.push_back(ys_mod[pi][comb[j]]);
                    }
                    sec[pi] = lagrange_eval_at_mod(sxs, sys, 0, PRIMES[pi]);
                }
                // count matches
                int matches = 0;
                for (int i = 0; i < n; ++i) {
                    bool ok = true;
                    for (int pi = 0; pi < Pn && ok; ++pi) {
                        vector<ll> sxs, sys;
                        sxs.reserve(k); sys.reserve(k);
                        for (int j = 0; j < (int)comb.size(); ++j) {
                            sxs.push_back(xs[comb[j]]);
                            sys.push_back(ys_mod[pi][comb[j]]);
                        }
                        ll v = lagrange_eval_at_mod(sxs, sys, xs[i], PRIMES[pi]);
                        if (v != ys_mod[pi][i]) ok = false;
                    }
                    if (ok) matches++;
                }
                if (matches > bestMatchCount) {
                    bestMatchCount = matches;
                    bestSubset = comb;
                    for (int pi = 0; pi < Pn; ++pi) bestSecretResidues[pi] = sec[pi];
                }
                return;
            }
            for (int i = start; i <= n - left; ++i) {
                comb.push_back(i);
                rec(i+1, left-1);
                comb.pop_back();
            }
        };
        rec(0, k);
    } else {
        // randomized sampling
        vector<int> pool(n);
        iota(pool.begin(), pool.end(), 0);
        mt19937 rng(1234567);
        int ITER = 5000;
        for (int it = 0; it < ITER; ++it) {
            shuffle(pool.begin(), pool.end(), rng);
            vector<int> subset(pool.begin(), pool.begin() + k);
            vector<ll> sec(Pn);
            for (int pi = 0; pi < Pn; ++pi) {
                vector<ll> sxs(k), sys(k);
                for (int j = 0; j < k; ++j) { sxs[j] = xs[subset[j]]; sys[j] = ys_mod[pi][subset[j]]; }
                sec[pi] = lagrange_eval_at_mod(sxs, sys, 0, PRIMES[pi]);
            }
            int matches = 0;
            for (int i = 0; i < n; ++i) {
                bool ok = true;
                for (int pi = 0; pi < Pn && ok; ++pi) {
                    vector<ll> sxs(k), sys(k);
                    for (int j = 0; j < k; ++j) { sxs[j] = xs[subset[j]]; sys[j] = ys_mod[pi][subset[j]]; }
                    ll v = lagrange_eval_at_mod(sxs, sys, xs[i], PRIMES[pi]);
                    if (v != ys_mod[pi][i]) ok = false;
                }
                if (ok) matches++;
            }
            if (matches > bestMatchCount) {
                bestMatchCount = matches;
                bestSubset = subset;
                for (int pi = 0; pi < Pn; ++pi) bestSecretResidues[pi] = sec[pi];
            }
        }
    }

    if (bestMatchCount < 0) {
        cerr << "Failed to find a consistent polynomial candidate.\n";
        return 1;
    }

    // Combine residues using Garner CRT
    vector<ll> rvec(Pn);
    for (int pi = 0; pi < Pn; ++pi) rvec[pi] = (bestSecretResidues[pi] % PRIMES[pi] + PRIMES[pi]) % PRIMES[pi];
    i128 secret128 = garner(PRIMES, rvec);

    // Detect wrong shares (those not fitting the polynomial from bestSubset)
    vector<int> wrongIndices;
    // prepare sx,sy for bestSubset per prime
    vector<vector<ll>> sx_p(Pn), sy_p(Pn);
    for (int pi = 0; pi < Pn; ++pi) {
        sx_p[pi].resize(k);
        sy_p[pi].resize(k);
        for (int j = 0; j < k; ++j) {
            sx_p[pi][j] = xs[bestSubset[j]];
            sy_p[pi][j] = ys_mod[pi][bestSubset[j]];
        }
    }
    for (int i = 0; i < n; ++i) {
        bool ok = true;
        for (int pi = 0; pi < Pn && ok; ++pi) {
            ll v = lagrange_eval_at_mod(sx_p[pi], sy_p[pi], xs[i], PRIMES[pi]);
            if (v != ys_mod[pi][i]) ok = false;
        }
        if (!ok) wrongIndices.push_back(i);
    }

    // Output results
    cout << "Secret: " << i128_to_string(secret128) << "\n";
    if (wrongIndices.empty()) {
        cout << "Wrong shares: []\n";
    } else {
        cout << "Wrong shares indices (0-based parsed order): [";
        for (size_t i = 0; i < wrongIndices.size(); ++i) {
            if (i) cout << ", ";
            cout << wrongIndices[i];
        }
        cout << "]\n";
        cout << "Wrong share keynames: [";
        for (size_t i = 0; i < wrongIndices.size(); ++i) {
            if (i) cout << ", ";
            cout << '"' << shares[wrongIndices[i]].keyname << '"';
        }
        cout << "]\n";
    }
    return 0;
}

